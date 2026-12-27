"""Exact signed Weyl-cycle calculations. See sections 17-19 of solution.md."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from math import gcd, lcm, factorial, prod, isqrt
from fractions import Fraction as F
from functools import cache
from collections import defaultdict, Counter
from explore import divisors, is_prime_power
from linear import T, primes, phi

def families():
    for n in range(2,20):
        if n<=4: yield 'S',n
        if n>=3: yield 'B',n
        if n>=4:
            yield '+',n
            yield '-',n

def dim(t,n):
    return 2*n+(t=='B')

def cases(t,n,q):
    return (t!='B' or q%2) and (t,n,q) not in {
        ('S',2,2),('S',2,3),('S',2,4),('S',2,5),('S',3,2),('S',3,3),
        ('S',4,2),('+',4,2),('+',4,3),('-',4,2)}

def frac(n,t,coord,spin=False):
    # coord(j,b) = (fraction allowed, spin-character-weighted allowed fraction)
    # on a cyclic torus. Take Fourier sums over the specified global constraints.
    ans=F(0)
    vals=[None]+[[coord(j,b) for b in [0,1]] for j in range(1,n+1)]
    for e in range(1+(t in '+-')):
        for h in range(1+spin):
            c=[None]+[(vals[j][0][h]+(-1)**e*vals[j][1][h])/2 for j in range(1,n+1)]
            a=[F(1)]
            for k in range(1,n+1):
                a.append(sum(a[k-j]*c[j] for j in range(1,k+1))/k)
            ans+=(-1)**(e*(t=='-'))*a[n]
    assert 0<=ans<=1 and type(ans) is F
    return 1-ans

def order(t,n,q,m):
    spin=t!='S' and q%2==1
    def co(j,b):
        v=q**j-(-1)**b
        index=v//gcd(m,v)
        return (F(1,index),F(1 if index%2==0 else 0,index))
    return frac(n,t,co,spin)

def reduce_list(vals):
    a=[]
    for m in sorted(set(vals),reverse=True):
        if all(x%m for x in a): a.append(m)
    return a

def orders(t,n,q,ms):
    A=Counter()
    for m in reduce_list(ms):
        for d,r in list(A.items()):
            A[gcd(m,d)]-=r
        A[m]+=1
    ans=1-sum(r*(1-order(t,n,q,m)) for m,r in A.items() if r)
    assert 0<=ans<=1
    return ans

@cache
def exps(j,b):
    return tuple(d for d in divisors(j*(1+b)) if not b or j%d)

@cache
def firstprime(d):
    return next(r for r in primes(1000) if (r-1)%d==0)

def miss(t,n,ds):
    # ds = missing primitive degrees e>=3 (one absent prime power for each)
    return frac(n,t,lambda j,b: (F(1,prod(firstprime(d) for d in exps(j,b) if d in ds)),))

@cache
def cyclo(q,d):
    return (q**d-1)//prod(cyclo(q,i) for i in divisors(d) if i<d)

@cache
def primitive(q,d):
    m=cyclo(q,d)
    for i in divisors(d):
        if i==d: continue
        while (k:=gcd(m,q**i-1))>1: m//=k
    return m

@cache
def degrees(n,t):
    return sorted({d for j in range(1,n+1) for b in [0,1]
                  if j<n or t in 'SB' or (t=='-')==b for d in exps(j,b) if d>2})

def compact(x):
    return int(x*10**6)
