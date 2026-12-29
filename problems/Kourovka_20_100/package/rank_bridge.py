"""Rank experiment for the general sufficient condition in Section 14.
All subsets are tested up to multiplication by a common scalar.
This experiment is separate from the all-prime interval sieve.
"""
from itertools import combinations
from math import prod,comb,gcd,isqrt
from functools import lru_cache
import sys

def field(N):
    p=1000*N+1
    while any(p%j==0 for j in range(2,isqrt(p)+1)):p+=N
    for g in range(2,p):
        if pow(g,N,p)==1 and all(pow(g,i,p)!=1 for i in range(1,N)):
            return p,g
    raise AssertionError

def rank(B,p):
    n=len(B);s=n//2
    idx=frozenset(range(n))
    R={}
    @lru_cache(None)
    def P(T):
        if not T:return 1
        return sum(pow(B[i],len(T)-1,p)*P(T-{i}) for i in T)%p
    for U in combinations(range(n),s):
        U=frozenset(U)
        V=idx-U
        a=prod(B[i] for i in U)%p
        L=[(-a*pow(B[i],-1,p)*P(U-{i})*P(V) if i in U else
            pow(B[i],len(V)-1,p)*P(V-{i})*P(U))%p for i in range(n)]
        assert sum(L)%p==0
        for i,x in enumerate(L):
            if x:
                if i in R:L=[(a-x*b)%p for a,b in zip(L,R[i])]
                else:
                    R[i]=[a*pow(x,-1,p)%p for a in L];break
        if len(R)==n-1:break
    P.cache_clear()
    return len(R)
def run(top):
    total=count=0
    for N in range(2,top+1):
        p,g=field(N)
        orbits=0
        for n in range(2,N+1):
            covered=0
            for v in combinations(range(1,N),n-1):
                w=(0,)+v
                if any(tuple(sorted((i-y)%N for i in w))<w for y in w):continue
                assert rank([pow(g,i,p) for i in w],p)==n-1,(N,w)
                orbits+=1
                covered+=len({tuple(sorted((i-y)%N for i in w)) for y in range(N)})
            assert covered==comb(N,n)
            total+=covered
        count+=orbits
        print('N',N,'p',p,'root',g,'orbits',orbits,flush=True)
    print('PASS full rank modulo constants',count,'orbits covering',total,'sets')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(int(sys.argv[1]))
