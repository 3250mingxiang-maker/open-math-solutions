"""Recheck the sieve independently at small lengths and every modular witness.
Uses GMP via gmpy2 rather than the native sieve. No dependency on its DLL.
For the field polynomials multiply *monic* factors (T + i^q) in balanced trees,
with reversed coefficient indexing, without using the generator's leaf code.
"""
import sys,json
from pathlib import Path
from math import gcd,prod,isqrt
from time import perf_counter
from collections import Counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'localmath'))
import gmpy2 as g
from flint import ctx,nmod_poly
ctx.threads=1
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def small(rows,limit):
    # Compute complete rows, no truncation and no in-place updates.
    A=C=[g.mpz(1)]
    for n in range(1,limit+1):
        A=[x+n*y for x,y in zip(A+[0],[0]+A)]
        C=[x+(n*n)*y for x,y in zip(C+[0],[0]+C)]
        if n==1:continue
        m=n//2
        assert A[m].bit_length()==rows[n][0]
        small=g.primorial(2*n)
        near=g.gcd(A[m],small//g.primorial(n+1))
        big=g.gcd(A[m],A[m+1] if n%2 else C[m])
        while (a:=g.gcd(big,small))!=1:big//=a
        assert (near,big)==rows[n][1:],(n,near,big)
    print('PASS independent complete integer rows through',limit,flush=True)
def poly(n,p,q):
    level=[nmod_poly([pow(i,q,p),1],p) for i in range(n,0,-1)]
    while len(level)>1:
        ln=len(level)//2
        level=[level[i]*level[ln+i] for i in range(ln)]+level[2*ln:]
    assert level[0].degree()==n and level[0][n]==1
    return level[0]
def recompute(upper):
    raw=(root/'central_candidates.txt').read_text(encoding='ascii').splitlines()
    rows={}
    for n,line in enumerate(raw,2):
        i,h,l,r=line.split()
        assert n==int(i) and int(h)>0
        rows[n]=(int(h),int(l,16),int(r,16))
    cert=json.loads((root/'central_witnesses.json').read_text(encoding='ascii'))
    assert cert['limit']==len(raw)+1==16384
    start=perf_counter()
    small(rows,upper)
    den={i:[1,1] for i in rows}
    jobs=set();stats=Counter()
    for n,p,mode,q,*args in cert['tests']:
        assert n in rows and n+1<p and prime(p) and gcd(p-1,q)==1
        assert (n,p) not in jobs
        jobs.add((n,p));den[n][int(p>2*n)]*=p
        if mode=='middle':
            j,v=args
            assert j in (n//2,n-n//2) and 0<v<p
            assert int(poly(n,p,q)[n-j])==v
        else:
            assert mode=='complement' and q==1
            d=p-1-n
            assert 1<=d<=n and args==[d//2] and n*(n+1)%p!=0
            H=poly(d,p,q)
            assert all(H[d-i]!=0 for i in range(1,d//2+1))
        stats[mode,q]+=1
        if len(jobs)%1000==0:print('witnesses',len(jobs),'seconds',round(perf_counter()-start,1),flush=True)
    assert all(tuple(den[n])==rows[n][1:] for n in rows)
    print('PASS all recorded factors and',len(jobs),'modular witnesses',dict(stats),'seconds',round(perf_counter()-start,1))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    recompute(int(sys.argv[1]))
