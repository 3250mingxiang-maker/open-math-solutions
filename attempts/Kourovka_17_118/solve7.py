"""Blocked exact elimination over F7. Reads the separate search output matrices."""
from det_search import *
import time
vl=ct.CDLL(str(Path('v7.dll').resolve()))
def panel(a):
    m,n=a.shape
    y=np.empty_like(a);p=np.empty(m,dtype=np.int32);s=np.empty_like(p)
    t=np.empty((m,n),dtype=np.uint16)
    r=vl.panel(m,n,ptr(a),ptr(y),ptr(p),ptr(s),ptr(t))
    assert 0<=r<=m
    if not r:return None
    p=p[:r]
    assert np.array_equal(y[:r,p],np.eye(r,dtype=np.uint8))
    free=np.ones(n,dtype=bool)
    free[p]=False
    j=np.flatnonzero(free).astype(np.int32)
    h=np.ascontiguousarray(y[:r,j])
    return np.concatenate([p,j]),h
def update(a,b):
    p,h=b;k,n=h.shape
    assert a.shape[1]==k+n
    out=np.empty((len(a),n),dtype=np.uint8)
    assert vl.update(len(a),k,n,ptr(a),ptr(p),ptr(h),ptr(out))==0
    return out
def check():
    r=np.random.default_rng(27)
    for m,n,z in [(13,120,19),(128,2576,587),(298,2403,1073),(247,897,254),(368,12000,2100)]:
        a=r.integers(0,7,(m,n),dtype=np.uint8)
        a[1::7]=a[0]
        start=perf_counter()
        b=panel(a);p,h=b
        assert not update(a,b).any()
        v=r.integers(0,7,(z,n),dtype=np.uint8)
        start=perf_counter()
        u=update(v,b)
        t=perf_counter()-start
        assert np.array_equal(u,(v[:,p[len(h):]]-v[:,p[:len(h)]].astype(np.float32)@h.astype(np.float32)).astype(np.int32)%7)
        print('PASS',m,n,z,'G MAC/s',round(z*h.size/t/1e9,2),flush=True)
def apply(A,panels):
    for b in panels:A=update(A,b)
    return A
def witness(g,panels):
    v=apply(g,panels)
    if not v.any():return None
    s=int(np.flatnonzero(v)[0])
    z=z8(v.size);z[s]=pow(int(v[0,s]),-1,7)
    for p,h in reversed(panels):
        y=z8(len(p));y[p[len(h):]]=z
        y[p[:len(h)]]=(-(h.astype(np.float32)@z.astype(np.float32)).astype(np.int32))%7
        z=y
    assert g.astype(np.int32)@z%7==1
    return z
def solve(seed,wait):
    start=perf_counter()
    tag='run'+str(seed)+'_'
    T=np.load(tag+'tables.npy')
    g=np.load(tag+'goal.npy')
    d=len(T)
    panels=[]
    rank=0
    done=[]
    print('columns',d,flush=True)
    for label in ['6','8','10','12','14','16','twelve','18','7','9','11','13','15']:
        path=tag+label+'.npy'
        if wait and label.isdigit():
            while not Path('det_search_log.txt' if int(label)%2==0 else 'odd_log.txt').read_text(encoding='utf-8-sig').count('prefix '+label+' raw rows'):
                time.sleep(4)
        A=np.load(path,mmap_mode='r')
        assert A.shape[1]==d
        done.append(path)
        for j in range(0,len(A),1536):
            B=apply(np.ascontiguousarray(A[j:j+1536]),panels)
            while B.size:
                h=256
                p=panel(B[:h])
                B=B[h:]
                if p is not None:
                    rank+=len(p[1])
                    panels.append(p)
                    if B.size:B=update(B,p)
            print('  ',label,min(j+1536,len(A)),rank,round(perf_counter()-start,2),flush=True)
        z=witness(g,panels)
        print('after',label,'rank',rank,'target survives',z is not None,'elapsed',round(perf_counter()-start,2),flush=True)
        if z is None:return
        np.save(tag+'z'+label,z)
    for file in done:
        a=np.load(file,mmap_mode='r')
        for i in range(0,len(a),512):assert not (a[i:i+512].astype(np.int32)@z%7).any()
    data=[[''.join(''.join('0123456789abcdefgh'[int(v)] for v in h) for h in tab),int(c)] for tab,c in zip(T,z) if c]
    with gzip.GzipFile('det19.json.gz','wb',mtime=0) as f:f.write(json.dumps(data,separators=(',',':')).encode('ascii'))
    print('PASS on all assembled equations, nonzero columns',len(data),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    if len(sys.argv)==1:check()
    else:solve(int(sys.argv[1]),'--wait' in sys.argv)

