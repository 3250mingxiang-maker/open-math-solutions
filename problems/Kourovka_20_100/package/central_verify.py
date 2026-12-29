"""Independent checks and modular witness generation for the Round 3 sieve.
A candidate is excluded either by a nonzero middle coefficient, or by
nonvanishing coefficients on the complementary interval. See solution.md.
"""
from pathlib import Path
from math import gcd,isqrt,prod,comb
from collections import Counter
import sys
import json
from time import perf_counter
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'localmath'))
from flint import nmod_poly,ctx
ctx.threads=1

def isprime(p):
    return p>=2 and all(p%k for k in range(2,isqrt(p)+1))
def elementary(n,p,q):
    def tree(lo,hi):
        if hi-lo<=16:
            e=[1]
            for i in range(lo,hi):
                u=pow(i,q,p)
                e.append(0)
                for j in range(len(e)-1,0,-1):e[j]=(e[j]+u*e[j-1])%p
            return nmod_poly(e,p)
        mid=(lo+hi)//2
        return tree(lo,mid)*tree(mid,hi)
    return tree(1,n+1)

def candidates(limit,filename):
    raw=Path(filename).read_text(encoding='ascii').splitlines()
    assert limit<=1+len(raw)
    primes=[p for p in range(2,2*limit+1) if isprime(p)]
    for n in range(2,limit+1):
        k,bits,u,r=raw[n-2].split()
        assert n==int(k) and int(bits)>0
        u,r=int(u,16),int(r,16)
        assert u>=1 and r>=1
        if u>1:
            for p in primes:
                if p>2*n or u==1:break
                if n+1<p and u%p==0:
                    u//=p
                    yield n,p,'near'
        assert u==1,(n,u)
        if r>1:
            assert r>2*n and isprime(r)
            yield n,r,'far'

def certify(n,p):
    assert p>n+1 and isprime(p)
    m=n//2
    e=elementary(n,p,1)
    assert not e[m],(n,p)
    if e[n-m]:return ['middle',1,n-m,int(e[n-m])]
    if p>2*n:assert not elementary(n,p,2)[m]
    # Work in the original field first. In the odd case e1 is needed too.
    d=p-1-n
    assert int(e[1])==n*(n+1)//2%p!=0
    if d<=n:
        z=elementary(d,p,1)
        if all(z[i] for i in range(1,d//2+1)):
            return ['complement',1,d//2]
    for q in range(2,p-1):
        if gcd(q,p-1)!=1:continue
        a=elementary(n,p,q)
        for i in set((m,n-m)):
            if a[i]:return ['middle',q,i,int(a[i])]
        if (n%2==0 or a[1]):
            z=elementary(d,p,q)
            if all(z[i] for i in range(1,d//2+1)):
                return ['complement',q,d//2]
    raise AssertionError(('unresolved',n,p))

def main(limit,filename,outfile):
    start=perf_counter()
    tests={}
    kinds=Counter()
    for n,p,region in candidates(limit,filename):
        result=certify(n,p)
        tests[n,p]=result
        kinds[region,result[0],result[1]]+=1
        if len(tests)%500==0:
            print(len(tests),'certified at',n,'seconds',round(perf_counter()-start,1),flush=True)
    print('cases',len(tests),'distribution',dict(kinds))
    print('largest complement check',max((v[2],n,p) for (n,p),v in tests.items() if v[0]=='complement'))
    if outfile:
        Path(outfile).write_text(json.dumps(dict(limit=limit,tests=[[n,p,*v] for (n,p),v in tests.items()]),separators=(',',':'))+'\n',encoding='ascii')
    print('PASS all candidates through',limit,'seconds',round(perf_counter()-start,2))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main(int(sys.argv[1]),sys.argv[2],sys.argv[3] if len(sys.argv)>3 else None)
