"""Order certificates for small irreducible subgroups of symplectic groups."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import gcd, lcm, factorial, prod
from linear import T, phi, primes
from explore import divisors
from collections import Counter
from alternating import partitions
from functools import cache


def factors(n):
    d=2
    while d*d<=n:
        if n%d==0:
            b=1
            while n%d==0:
                n//=d
                b*=d
            yield d,b
        d+=1
    if n>1:
        yield n,n


def effective(n,q):
    cap=q**(2*n)*gcd(2,q-1)
    L=lcm(*(q**j+s for j in range(1,n+1) for s in (-1,1)))
    ds=[1]
    for p,a in factors(L):
        old=len(ds)
        while a>1:
            ds.extend(d*a for d in ds[:old] if d*a<cap)
            a//=p
    return ds


@cache
def items(n,q):
    return [(j,q**j-1,q**j+1) for j in range(n,0,-1)]


def exact(n,q,M):
    B=[F(0)]+[(F(gcd(M,x),x)+F(gcd(M,y),y))/2
              for j,x,y in reversed(items(n,q))]
    u=[F(1)]
    for k in range(1,n+1):
        u.append(sum(u[k-j]*B[j] for j in range(1,k+1))/k)
    return 1-u[-1]


def small(n,q):
    D=10**6
    ds=effective(n,q)
    count=0
    low=F(1)
    arg=None
    for M in ds:
        X=0
        for j,x,y in items(n,q):
            X += (D*(x-gcd(x,M)))//(2*j*x)+(D*(y-gcd(y,M)))//(2*j*y)
            if X*236>89*D:
                break
        else:
            count+=1
            v=exact(n,q,M)
            if low>v:
                low,arg=v,M
    return len(ds),count,low,arg


def deleted(n):
    def spec(p):
        a=[]
        for j in p:
            d=j
            while d%2==0:
                d//=2
            for t in divisors(d):
                a.extend([t]*(phi(t)*j//d))
        a.remove(1)
        if sum(p)%2==0:
            a.remove(1)
        return tuple(sorted(a))
    allowed={spec(p) for b in (2*n+1,2*n+2) for p in partitions(b)}
    law=[Counter({():F(1)})]
    for k in range(1,n+1):
        data=Counter()
        for j in range(1,k+1):
            for size in (2**j-1,2**j+1):
                for t in divisors(size):
                    v=F(phi(t),2*k*size)
                    for a,b in law[k-j].items():
                        data[tuple(sorted(a+(t,)*(2*j)))]+=b*v
        assert sum(data.values())==1
        law.append(data)
    return sum(v for s,v in law[n].items() if s not in allowed)


def gl(d,q):
    return prod(q**d-q**i for i in range(d))


def main():
    for n,q in [(i,2) for i in range(5,19)]+[(5,3),(5,4),(5,5)]:
        a,b,v,M=small(n,q)
        assert v>T
        print("small S",n,q,"divisors",a,"exact checks",b,"min of exact checks",
              v if b else "-", "at", M,flush=True)
    for n in range(5,19):
        v=deleted(n) if n<7 else exact(n,2,factorial(2*n+2))
        assert v>T
        print("deleted module",n,"lower millionths",int(v*10**6))
    rows=[(6,2,4*7800),(10,2,2*44352000),(11,2,495766656000),
          (17,2,2*gl(6,2)),(17,2,6*9196830720),(5,3,4*13685760)]
    for n,q,M in rows:
        v=exact(n,q,M)
        assert v>T
        print("BW row",n,q,M,"lower millionths",int(v*10**6))
    for n in range(5,19):
        # Odd extension field case, using the full GL order.
        for b in primes(n):
            if b>2 and n%b==0:
                assert exact(n,2,b*gl(2*n//b,2**b))>T
        assert sum(F(1,2*j+1) for j in range(n//2+1,n+1))>T
        if n not in (6,):
            assert sum((1-F(3,4*j+2))/(2*j) for j in range(n//2+1,n+1))>T
    assert F(2,9)*F(2,3)+F(2,11)>T
    assert F(1,9)+F(1,11)+F(1,13)>T
    assert F(1,9)+F(1,11)+F(1,6)*F(2,3)>T
    assert F(1,9)+F(1,11)+F(1,10)*F(30,31)>T
    assert ((1+F(1,4))*(F(419,1000)-F(1,162))+
            F(1,8)*(F(419,1000)-F(1,18)))/2>T
    print("remaining small-rank inequalities pass")


if __name__=="__main__":
    main()
