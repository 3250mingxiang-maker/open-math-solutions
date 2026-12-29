"""Gcd of off-center elementary coefficients with their reversals.
For each survivor test odd prime powers using the same elementary argument
as short_complement.py. The 2|j=d boundary is intentionally omitted.
"""
from pathlib import Path
import sys
from time import perf_counter
from short_complement import prime,coefficients
import gmpy2 as g
def run(bound,cutoff=16384):
    assert 2<=bound<=cutoff
    qs=[i for i in range(3,cutoff+1,2) if prime(i)]
    small=g.primorial(cutoff)
    start=perf_counter()
    E=[g.mpz(1)]
    tests=exceptions=0
    for d in range(1,bound+1):
        E.append(g.mpz(0))
        for j in range(d,0,-1):E[j]=g.add(E[j],g.mul(E[j-1],d))
        for j in range(1,(d+1)//2):
            assert 2*j<d
            tests+=1
            N=g.gcd(E[j],E[d-j])
            while N>1:
                a=g.gcd(N,small)
                if a==1:break
                N//=a
            if N==1:continue
            exceptions+=1
            Q=2
            for q in qs:
                F=coefficients(d,q,int(N))
                if g.gcd(N,int(F[j]),int(F[d-j]))==1:Q*=q
                if Q>=N:break
            assert Q>=N,(d,j,N,Q)
            print('extra',d,j,N,q,flush=True)
        if d%256==0 or d==bound:print('through',d,'pairs',tests,'extra',exceptions,'seconds',round(perf_counter()-start,2),flush=True)
    assert tests==((bound-1)**2)//4
    print('PASS off-center d <=',bound,'p >',cutoff)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(int(sys.argv[1]))
