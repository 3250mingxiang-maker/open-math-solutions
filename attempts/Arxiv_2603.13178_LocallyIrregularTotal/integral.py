"""Cut-imbalance feasibility search on graph6 input."""
from pathlib import Path
import ctypes as c
import gzip
from sweep import sources,np

dll=c.CDLL(str(Path('integral.dll').resolve()))
dll.test.argtypes=[c.c_void_p,c.c_int,c.c_char_p,c.c_int,c.c_int,c.c_void_p]
work=c.create_string_buffer(500000)
def test(n,buf):
    assert 1<=n<=15
    stride=2+(n*(n-1)//2+5)//6
    rows,res=divmod(len(buf),stride)
    assert res==0
    out=np.zeros((rows,n),np.int32)
    i=dll.test(work,n,buf,rows,stride,out.ctypes.data)
    return i, out, buf[i*stride:(i+1)*stride] if i>=0 else None

if __name__=='__main__':
    for n in sources:
        stride=2+(n*(n-1)//2+5)//6
        fp=gzip.open('graph10.g6.gz','rb') if n==10 else open(f'graph{n}.g6','rb')
        rows=0
        maxabs=0
        with fp:
            while buf:=fp.read(65536*stride):
                i,out,l=test(n,buf)
                if i>=0:
                    print('failed',n,rows+i,l,flush=True)
                    break
                rows+=len(out)
                maxabs=max(maxabs,int(np.max(np.abs(out))))
                if rows%1048576==0:print(n,rows,flush=True)
            else:print('passed',n,rows,'max magnitude used',maxabs,flush=True)
