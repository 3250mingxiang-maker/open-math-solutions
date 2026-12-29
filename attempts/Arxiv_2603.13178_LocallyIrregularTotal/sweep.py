"""Search all graph6 rows, then check the certificates with NumPy.

Run from this directory.  Optional 'replay' reads saved certificates without
loading any native code or SAT solver.  Requires Python assertions enabled.
"""
import os,sys,ctypes,gzip,hashlib,time
from pathlib import Path
for k in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[k] = '1'
import numpy as np
if not __debug__:
    raise RuntimeError('Run without -O')

sources = {
    8: (12346, '546a249902101c97d3aa590f93e53366854bd0a6f405aa59bdb32d25c57f845a'),
    9: (274668,'839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123'),
    10:(12005168,'a16f47a95e3e174f4b08042fec95dce8b67712b0e465b5097ffd9334dde2faf8')
}


def check(buf,n,ans):
    # graph6 orders the pairs by higher endpoint, then lower endpoint
    j,i = np.tril_indices(n,-1)
    a = np.frombuffer(buf,np.uint8).reshape(len(ans),-1)
    assert (a[:,0]==63+n).all() and (a[:,-1]==10).all()
    chars = a[:,1:-1]
    assert chars.min()>=63 and chars.max()<=126
    bits = np.unpackbits(chars-63,axis=1).reshape(len(ans),-1,8)[:,:,2:].reshape(len(ans),-1)
    assert not bits[:,len(i):].any()
    edges = bits[:,:len(i)]
    cert = np.unpackbits(ans.view(np.uint8).reshape(-1,8),axis=1,bitorder='little')
    r = cert[:,:len(i)]
    assert not cert[:,len(i):45].any() and not cert[:,45+n:].any()
    assert (r<=edges).all()
    v = cert[:,45:45+n]
    inc = np.zeros((len(i),n),np.uint8)
    inc[np.arange(len(i)),i]=inc[np.arange(len(i)),j]=1
    # uint8 is exact here since all totals are at most 10
    for selection,vertices in ((r,v),(edges-r,1-v)):
        totals = selection @ inc + vertices
        assert not ((totals[:,i]==totals[:,j]) & selection.astype(bool)).any()
    return np.bincount(r.sum(axis=1,dtype=np.int32),minlength=46)


def fill(rows,n,buf,stride):
    ans=np.empty(rows,dtype='<u8')
    dll.sweep(n,rows,buf,stride,ctypes.c_void_p(ans.ctypes.data),256)
    misses=np.flatnonzero(ans==np.uint64(2**64-1))
    for row in misses:
        import explore
        line=buf[row*stride:(row+1)*stride].strip()
        g=explore.nx.from_graph6_bytes(line)
        result=explore.solve(g)
        if result is None:
            raise RuntimeError(('investigate unsat',n,line))
        v,e=result
        ans[row]=sum(v[t]<<(45+t) for t in g)+sum(b<<(j*(j-1)//2+i) for (i,j),b in e.items())
    return ans,len(misses)


def run(n,replay):
    cnt,sha=sources[n]
    file=Path(f'graph{n}.g6'+('.gz' if n==10 else ''))
    assert hashlib.sha256(file.read_bytes()).hexdigest()==sha
    stride=2+(n*(n-1)//2+5)//6
    path=Path(f'cert{n}.bin')
    found=other=0
    hist=np.zeros(46,dtype=np.int64)
    start=time.monotonic()
    with (gzip.open if n==10 else open)(file,'rb') as data, path.open('rb' if replay else 'wb') as out:
        while buf:=data.read(stride*65536):
            rows,rem=divmod(len(buf),stride)
            assert not rem
            if replay:
                ans=np.frombuffer(out.read(rows*8),'<u8')
                assert len(ans)==rows
            else:
                ans,fallback=fill(rows,n,buf,stride)
                other+=fallback
                out.write(ans.tobytes())
            hist+=check(buf,n,ans)
            found+=rows
            if found%1048576==0: print(n,found,'checked',round(time.monotonic()-start,2),flush=True)
        assert found==cnt==hist.sum()
        if replay:
            assert not out.read(1)
    print(n,found,'verified', 'replay' if replay else f'{other} SAT fallbacks',
          {int(i):int(hist[i]) for i in np.flatnonzero(hist)},hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)

if __name__=='__main__':
    replay='replay' in sys.argv
    if not replay:
        dll=ctypes.CDLL(str(Path('sweep.dll').resolve()))
        dll.sweep.restype=None
        dll.sweep.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_char_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_int]
    for n in sources:
        run(n,replay)
