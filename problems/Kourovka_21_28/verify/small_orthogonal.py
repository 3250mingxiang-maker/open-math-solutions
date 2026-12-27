"""Exact Weyl cycle calculations with type and spinor norm constrained."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from collections import defaultdict, Counter
from math import gcd, prod
from fractions import Fraction as F
from explore import divisors,is_prime_power
from linear import T

N=19


def coordinates(q,j):
    # Yield multiplicity in cyclic torus of a fixed sign, before normalizing.
    # neg denotes a self-reciprocal orbit of degree 2*d, excluding +/-1.
    for b in (0,1):
        v=q**j-(-1)**b
        for spin in range(2 if q%2 else 1):
            def cnt(t):
                m=gcd(t,v)
                if q%2==0:
                    return m
                if (v//m)%2:
                    assert m%2==0
                    return m//2
                return m if spin==0 else 0
            rank,neg={},{}
            simple=cnt(2)
            for d in divisors(j):
                rank[d]=cnt(q**d-1)+cnt(q**d+1)-simple-sum(
                    rank[u] for u in divisors(d) if u<d)
                neg[d]=cnt(q**d+1)-simple-sum(
                    neg[u] for u in divisors(d) if u<d and (d//u)%2)
                pos=rank[d]-neg[d]-(simple if d==1 else 0)
                assert pos>=0 and neg[d]>=0
                if pos:
                    yield pos,v,b,spin,d,False,False
                if neg[d]:
                    yield neg[d],v,b,spin,d,True,False
            if simple:
                yield simple,v,b,spin,1,False,True
            assert sum(rank.values())==v//gcd(v,2)


def law(q,ideal=False):
    # All probabilities are scaled by D[n] to keep the recurrence integral.
    D=[1]
    for n in range(1,N+1):
        D.append(D[-1]*2*n*(q**(2*n)-1))
    table=[None]+[([(1,1,i,0,j,bool(i),False) for i in (0,1)] if ideal else
                   list(coordinates(q,j))) for j in range(1,N+1)]
    sums=[{(1,0,0,False):1}]
    signs=[{(0,0,0):1}]
    for n in range(1,N+1):
        ns=defaultdict(int)
        ng=defaultdict(int)
        for j in range(1,n+1):
            for count,v,b,t,d,neg,simple in table[j]:
                w,r=divmod(D[n],D[n-j]*n*2*v)
                assert not r
                w*=count
                for (mask,i,l,s),m in sums[n-j].items():
                    u=mask
                    for _ in range(j//d):
                        u|=u<<d
                    ns[u,i^b,l^t,s or simple]+=w*m
                flip=(1<<d) if neg and (j//d)%2 else 0
                for (mask,i,l),m in signs[n-j].items():
                    ng[mask^flip,i^b,l^t]+=w*m
        assert sum(ns.values())==sum(ng.values())==D[n]
        sums.append(ns)
        signs.append(ng)
        for b in (0,1,None):
            a=defaultdict(int)
            simple=0
            for (mask,i,l,s),m in ns.items():
                if l==0 and (b is None or b==i):
                    a[mask]+=m
                    if not s:
                        simple+=m
            z=sum(a.values())
            assert z*(1 if b is None else 2)*(2 if q%2 else 1)==D[n]
            g=defaultdict(int)
            for (mask,i,l),m in ng.items():
                if l==0 and (b is None or b==i):
                    g[mask]+=m
            assert sum(g.values())==z
            misses={k:F(sum(m for u,m in a.items() if not (u>>k)&1),z)
                    for k in range(1,n//2+1)}
            parity=F(sum(m for u,m in g.items() if u>>2),z)
            yield (n,b),(misses,F(simple,z),parity)


def check_coordinates():
    # Enumerate the actual exponents, independently of divisor inversion.
    for q in (2,3,4,5):
        for j in range(1,7):
            got=Counter()
            for b in (0,1):
                v=q**j-(-1)**b
                for exponent in range(v):
                    order=v//gcd(v,exponent)
                    d=next(t for t in range(1,j+1)
                           if (q**t-1)%order==0 or (q**t+1)%order==0)
                    neg=order>2 and (q**d+1)%order==0
                    got[v,b,exponent%2 if q%2 else 0,d,neg,order<=2]+=1
            assert got==Counter({tuple(k):count for count,*k in coordinates(q,j)})
    print("direct cyclic-coordinate checks",4*6)


def main():
    check_coordinates()
    ideal=dict(law(2,True))
    ideal_min=F(1)
    for (n,b),(miss,_,parity) in ideal.items():
        if n<3 or (n==3 and b is not None):
            continue
        loss=sum(F(4 if j==n else 1,j)*sum(F(32**d,32**j-1)
                 for d in divisors(j) if d<j) for j in range(2,n+1))
        val=min(parity,min(miss.values()))-loss
        ideal_min=min(ideal_min,val)
        assert loss<F(17,1000) and val>T,(n,b,val)
        assert min(parity,min(miss.values()))>=F(7,24)
        assert (1-sum(F(8,j*(32**j-1)) for j in range(1,n+1)))/2>T
    print("q >= 32 least lower bound",ideal_min)
    minimum=F(1)
    for q in range(2,32):
        if not is_prime_power(q):
            continue
        data=dict(law(q))
        results=[]
        for (n,b),(miss,avoid,parity) in data.items():
            if n<3 or (n==3 and b is not None) or (b is None and q%2==0):
                continue
            # Upstairs orthogonal group orders after the spinor constraint.
            order=prod(q**(2*i)-1 for i in range(1,n))
            if b is None:
                order=order*q**(n*n)*(q**(2*n)-1)//2
            else:
                order=order*q**(n*(n-1))*(q**n-(-1)**b)//gcd(q-1,2)
            assert all(order%p.denominator==0 for p in [avoid,parity,*miss.values()])
            for k,v in miss.items():
                if k==1 and q==2:
                    v+=data[n-1,b][0][1]/2
                results.append((v,n,str(b),"sum"+str(k)))
            if b is not None:
                results.append((avoid,n,str(b),"avoid"))
            if b is None:
                x=min(data[n,c][1] for c in (0,1))/2
                y=min(data[n-1,c][1] for c in (0,1))/q
                results.append((x+y,n,str(b),"line"))
            if (n,b)!=(4,0):
                results.append((parity,n,str(b),"parity"))
        v,n,b,k=min(results)
        assert v>T,(q,n,b,k,v)
        minimum=min(minimum,v)
        print("q",q,"min floor millionths",int(v*10**6),"at",n,b,k)
    print("q < 32 minimum",minimum)


if __name__=="__main__":
    main()
