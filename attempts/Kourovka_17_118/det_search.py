"""Reproducible determinant-column search. Compile det7.c in this directory.
All numbers used in the calculation of relations are exact integers."""
from det_rows import *
import ctypes as ct, random
lib=ct.CDLL(str(Path('det7.dll').resolve()))
def ptr(x):
    if x is None:return None
    assert x.flags.c_contiguous
    return ct.c_void_p(x.ctypes.data)
z8=lambda *a:np.zeros(a,dtype=np.uint8)
N=2858856
@cache
def expand(w):
    if len(w)==1:return {int(w):1}
    a,b=split(w)
    z=Counter()
    for u,c in expand(a).items():
        for v,d in expand(b).items():
            z[u*3**len(b)+v]+=c*d
            z[v*3**len(a)+u]-=c*d
    return {i:c%7 for i,c in z.items() if c%7}
def tabulate(n,seed):
    rg=random.Random(seed)
    t=set()
    while len(t)<n:
        L=rg.sample(range(18),18)
        h=tuple(sorted(tuple(sorted(L[i:i+3])) for i in range(0,18,3)))
        t.add(h)
    return np.array(sorted(t),dtype=np.uint8)
def symrows(L,d,t=None):
    meta=[];a=[];b=[]
    for bag in L:
        prev=''
        for i,w in enumerate(bag[:-1]):
            E=expand(w)
            meta.extend((len(w),len(E),(1<<(i-1)) if w==prev else 0));prev=w
            a.extend(E.keys());b.extend(E.values())
        meta.extend([len(bag[-1]),int(bag[-1] or '0',3)])
    assert len(meta)==20*len(L)
    M=np.array(meta,dtype=np.uint32);W=np.array(a,dtype=np.uint32);B=np.array(b,dtype=np.uint8)
    r=z8(len(L),d if t is None else 1)
    assert lib.runs(len(L),ptr(M),ptr(W),ptr(B),ptr(r),ptr(t))==0
    return r
def load_rows(n):
    with gzip.open(path(n),'rt') as f:return json.load(f)
def main(d,seed,odd=False):
    start=perf_counter()
    dt=lambda:round(perf_counter()-start,2)
    T=tabulate(d,seed)
    print('D',d,'seed',seed,flush=True)
    assert lib.make(d,ptr(T))==d
    print('incidence time',dt(),flush=True)
    prefix=f'run{seed}_'
    np.save(prefix+'tables',T)
    if not odd:
        g=z8(1,d)
        assert lib.goal(ptr(g),None)==0
        print('goal nonzeros',int(np.count_nonzero(g)),dt(),flush=True)
        np.save(prefix+'goal',g)
    for n in (range(7,16,2) if odd else range(6,19,2)):
        if odd:generate(n)
        L=load_rows(n)
        A=np.lib.format.open_memmap(prefix+str(n)+'.npy',mode='w+',dtype=np.uint8,shape=(len(L),d))
        for i in range(0,len(L),64):
            A[i:i+64]=symrows(L[i:i+64],d)
            if n>=14 and (i+64)%512==0:print(' ',n,i+64,dt(),flush=True)
        A.flush()
        print('prefix',n,'raw rows',len(A),'nonempty',int(np.any(A,axis=1).sum()),'time',dt(),flush=True)
        del A
if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    main(int(sys.argv[1]),int(sys.argv[2]),'--odd' in sys.argv)

