"""Sharper local bounds using explicit field orders. See rank_bounds.md."""
from rank_bounds import *

def factor(z):
    ans={}
    d=2
    while d*d<=z:
        if z%d==0:
            ans[d]=0
            while z%d==0:
                z//=d
                ans[d]+=1
        d+=1
    if z>1:
        ans[z]=1
    return ans

def part(x,r):
    i=1
    while x%r==0:
        i*=r
        x//=r
    return i

def I(a,H,q):
    m=a//2
    if not a:
        return 1
    f=q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    if H=='S':
        return f
    if H=='B':
        return 2*f
    return 2*q**(m*(m-1))*(q**m-(1 if H=='+' else -1))*prod(
        q**(2*i)-1 for i in range(1,m))

def profiles_q(n,H,q):
    for k,e,t,a in profiles(n,H):
        for r,v in factor(q**k-e).items():
            if r>2 and all((pow(q,2*i,r)-1)%r for i in range(1,k)):
                yield (k,e,t,a,r,r**v)

def fixed(n,H,q):
    assert 8<=n<32 and q>=3 and (H!='B' or q%2)
    assert n!=8 or H=='S'
    D=1 if H=='S' else (4 if q%2 else 2)
    sign=1 if H=='+' else -1
    z=(gcd(q-1,2) if H=='S' else 1 if H=='B' or q%2==0
       else gcd(q**(n//2)-sign,4)//2)
    g=I(n,H,q)//(D*z)
    def A(k,e,i):
        u=n-2*k*i
        hh=H if H in ('S','B') else ('+' if sign*e**i==1 else '-')
        return F(I(u,hh,q),(D if u>=3 else 1)*z)
    ordinary=exception=F(0)
    records=[]
    ps=tuple(profiles_q(n,H,q))
    assert {p[4] for p in ps}==set(factor_without_field(g,q))
    for k,e,t,a,r,rv in ps:
        ppart=rv**t*part(factorial(t),r)
        assert ppart==part(g,r)
        y=A(k,e,t)*(2*k*(q**k-e))**t*factorial(t)/ppart
        x=min(A(k,e,i)*q**(k*i*(i-1)//2)*prod(q**(k*j)-e**j for j in range(1,i+1))
              for i in range(1,t+1))
        # S1 and S2 exclusion, restricted to one local group and prime.
        omit=n==16 and H=='-' and (q,r) in ((3,41),(4,257))
        if omit:
            assert (q,r) in ((3,41),(4,257))
            assert g%(factorial(r)//2)!=0 and g%71!=0
        m=count_bound(n,q,omit)
        if H=='S':
            m=(m-n)//4+n  # the projective similitude index is at most two
        d1=power_upper(m*y,x/g,F(1,2)-F(1,n))
        d2=(power_upper(extra(n,H)*y,x/g,special_exponent(n,H))
            if extra(n,H) else F(0))
        records.append((d1,d2,r,k,e,x,y,m))
        ordinary=max(ordinary,d1)
        exception=max(exception,d2)
    p0=set(p[:4] for p in ps)
    y=lines(n,H,q,p0)
    v=moving(n,H,q,p0)
    return ordinary+exception+y+v,(ordinary,exception,y,v),records

def factor_without_field(g,q):
    # Factor through the known cyclotomic factors instead of trial-dividing g.
    for p in list(factor(q))+[2]:
        g//=part(g,p)
    primes=set()
    for i in range(1,17):
        for e in (1,-1):
            c=gcd(q**i-e,g)
            for p in factor(c):
                primes.add(p)
                g//=part(g,p)
        if g==1:
            break
    assert g==1
    return primes
