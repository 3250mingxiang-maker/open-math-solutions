"""Eliminate the arbitrary last position by treating its powers as separate unknowns."""
from certify_split import many, patterns

from random import Random


def rows(n, B):
    m = n//2
    pats = patterns(n)
    R = B[:m-1]
    T = B[m-1:2*m]
    assert len(T)==m+1
    plus = sorted({P for a,P,N,z in pats})
    minus = sorted({N for a,P,N,z in pats})
    AN = many(n,T,minus,True)
    A0 = many(n,R,sorted({P[:j]+P[j+1:] for P in plus for j in range(m)}))[0]
    for i,x in enumerate(T):
        AP = {P:sum(x**y*A0[P[:j]+P[j+1:]] for j,y in enumerate(P)) for P in plus}
        if n%2:
            values=[AP[P]*AN[i][N] for a,P,N,z in pats]
            order=tuple(R)+(x,)+tuple(T[:i]+T[i+1:])
        else:
            raise ValueError
        yield order,values


def rows_even(n,B):
    m=n//2
    pats=patterns(n)
    R=B[:m]
    T=B[m:]
    assert len(T)==m-1
    AP=many(n,R,sorted({P[:j]+P[j+1:] for a,P,N,z in pats for j in range(m)}),True)
    U=sorted({N[:j]+N[j+1:] for a,P,N,z in pats for j in range(m)})
    A0=many(n,T,U)[0]
    for i,x in enumerate(R):
        AN={N:sum(x**y*A0[N[:j]+N[j+1:]] for j,y in enumerate(N)) for a,P,N,z in pats}
        values=[AP[i][P[:j]+P[j+1:]]*AN[N] for a,P,N,z in pats for j in range(m)]
        order=tuple(R[:i]+R[i+1:])+tuple(T)+(x,)
        yield order,values


def matrix(n,seed=20100,extra=10):
    m=n//2
    r=Random(n+seed)
    width=len(patterns(n)) if n%2 else m*(m+1)
    D=[]
    while len(D)<width+extra:
        B=r.sample(range(1,n),n-1)
        D.extend((rows if n%2 else rows_even)(n,B))
    return D



