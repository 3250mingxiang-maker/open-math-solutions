"""All middle coefficients for one prime, by formal power series.
Requires local python-flint, which central_verify sets up with one thread.
"""
from central_verify import nmod_poly as Poly, elementary, isprime
from time import perf_counter
from math import gcd, isqrt
from collections import Counter
from pathlib import Path
import sys

def diagonal(p,n):
    # W=z U, z U^2=-log(1-zU). Precision n on U, with n < p.
    assert 1 <= n < p
    u=Poly([1],p)
    prec=1
    while prec<n:
        m=min(2*prec,n)
        v=1-u.left_shift(1)
        # Integral of -v'/v, divided by z.
        f=(-v.derivative()).mul_low(v.inverse_series_trunc(m),m).integral().right_shift(1)
        diff=u.mul_low(u,m)-f
        assert not diff.truncate(prec)
        # -diff/(2u-1/v), needed only above degree prec-1.
        w=m-prec
        den=2*u.mul_low(v,w)-1
        corr=diff.right_shift(prec).mul_low(v,w).mul_low(den.inverse_series_trunc(w),w)
        u-=corr.left_shift(prec)
        prec=m
    return u,u.mul_low(u,n)

def validate():
    tests=0
    for p in (17,41,73,193,257,601,1153):
        assert isprime(p)
        u,v=diagonal(p,p//2+1)
        fact=[1]
        for i in range(1,p):fact.append(fact[-1]*i%p)
        e=[1]
        for n in range(1,p-1):
            e.append(0)
            for j in range(n,0,-1):e[j]=(e[j]+n*e[j-1])%p
            s=n//2
            if n%2: assert int(v[s])*fact[n+1]%p==2*fact[s+1]*e[s]%p
            else: assert int(u[s])*fact[n+1]%p==fact[s]*e[s]%p
            tests+=1
    print("PASS diagonal vs descending integer recurrence",tests,flush=True)

def primes(limit):
    sieve=bytearray(b'\1')*(limit+1)
    sieve[:2]=b'\0\0'
    for i in range(2,isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i]=b'\0'*((limit-i*i)//i+1)
    return [i for i in range(17,limit+1,8) if sieve[i]]

def run(lo,hi,out):
    assert 16385<=lo<=hi
    start=perf_counter()
    count=total=0
    stats=Counter()
    with Path(out).open('w',encoding='ascii') as f:
        for p in primes(5*hi//2+1):
            N=p-1
            low=max(lo,2*N//5+1)
            top=min(hi,N-6145,(191*N+199)//200)
            if top<low: continue
            assert 2*N<5*low and N-top>=6145 and 200*(N-top+1)>9*N
            u,v=diagonal(p,top//2+1)
            count+=1
            total+=top-low+1
            for n in range(low,top+1):
                if (v if n%2 else u)[n//2]:continue
                s=n//2
                e=elementary(n,p,1)
                assert not e[s]
                for j in range(1,p-1):
                    if gcd(j,N)!=1:continue
                    if j>1:e=elementary(n,p,j)
                    t=s if e[s] else n-s
                    if e[t]:
                        stats[j]+=1
                        print(n,p,j,t,int(e[t]),file=f,flush=True)
                        break
                else:raise AssertionError((n,p))
            if count%250==0:print("through",p,"primes",count,"pairs",total,"witnesses",sum(stats.values()),"seconds",round(perf_counter()-start,2),flush=True)
    print("PASS range",lo,hi,"primes",count,"pairs",total,"witnesses",sum(stats.values()),"powers",dict(sorted(stats.items())),"seconds",round(perf_counter()-start,2),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    validate()
    if len(sys.argv)>1:run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])

