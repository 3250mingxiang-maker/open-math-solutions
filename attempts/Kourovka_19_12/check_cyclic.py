"""Exact capacity tests for linear_cyclic.md. No matching assumption is
used by these tests. The full binary cases are in binary_classes.cpp."""
from fractions import Fraction as F
from functools import cache
from math import prod
from collections import Counter,defaultdict
from itertools import product
from math import gcd
from check_rank_two import Field
from check_companions import pmul
def enumerate_labels(q,n):
 f=Field(q)
 one=(1,)
 polys=[[one]]+[
        [(a,)+t+(1,) for a in f.nz for t in product(f.F,repeat=d-1)]
        for d in range(1,n+1)]
 irr=defaultdict(list)
 fac={one:()}
 info={}
 for d in range(1,n+1):
    for i in range(1,d//2+1):
        for v in irr[i]:
            for u in polys[d-i]:
                fac[pmul(f,v,u)] = (v,)+fac[u]
    for u in polys[d]:
        if u not in fac:
            irr[d].append(u)
            fac[u]=(u,)
        e=gcd(q-1,*Counter(fac[u]).values())
        h=gcd(q-1,*(j for j,c in enumerate(u) if c))
        det=(f.logs[u[0]]+d*f.logs[f.N[1]])%(q-1)
        info[u]=(e,h,det)
 z=gcd(q-1,n)
 def gen(R,b):
    base=R[0] if R else one
    r=len(base)-1
    for j in range(max(1,r),b//2+1):
        for p in polys[j-r]:
            yield from gen((pmul(f,base,p),)+R,b-j)
    for p in polys[b-r]:
        T=(pmul(f,base,p),)+R
        if sum(info[u][2] for u in T)%(q-1): continue
        e,h=[gcd(z,*(info[u][i] for u in T)) for i in (0,1)]
        shift=sum((len(u)-1)*(len(u)-2)//2 for u in T)
        w=h*gcd(e,(q-1)//h*shift)
        cy=len(T)==1
        pri=len(set(fac[T[0]]))==1
        good=cy and any(len(u)==2 and v==1 for u,v in Counter(fac[T[0]]).items())
        yield w,cy,pri,good,e,T
 yield from gen((),n)

def census(q,n):
    rows=list(enumerate_labels(q,n))
    z=gcd(q-1,n)
    assert len(set(t for *_,t in rows))==len(rows)
    assert sum(cy for _,cy,*_ in rows)==q**(n-1)
    stats=Counter()
    for w,cy,pri,good,e,t in rows:
        bad=e>1
        for k,b in zip('KTUAES',(True, cy and not bad, bad or pri,
                                  bad or (not cy and pri),good,bad)):
            if b:stats[k]+=w
    assert all(a%z==0 for a in stats.values())
    K,T,U,A,E,S=[stats[c]//z for c in 'KTUAES']
    assert K<=2*T and 2*U<=K and A<=E
    print("n q",n,q,"labels",len(rows),"K T U A E split",K,T,U,A,E,S)

@cache
def divs(n):
    return [h for h in range(1,n+1) if n%h==0]

@cache
def jordan(n,a):
    return n**a-sum(jordan(d,a) for d in divs(n) if d!=n)

def test_large():
    p=[1]+[0]*255
    for i in range(1,256):
        for j in range(i,256):p[j]+=p[j-i]
    # exact number of irreducibles over F_2 with nonzero constant
    J={}
    for n in range(1,256):
        numerator=2**n-1-sum(d*J[d] for d in divs(n) if d<n)
        assert numerator%n==0
        J[n]=numerator//n
        if n>=11:
            assert sum(p[n//d]*J[d] for d in divs(n)) <= 2**(n-3)
    print("Exact binary primary counts through n=255 passed from n=11")
    for n in range(4,256):
        q={4:11,5:6,6:6,7:4,8:4}.get(n,3)
        # Use all h,d with hd|n. No divisibility by q-1 is imposed.
        K,S=F(0),F(0)
        for h in divs(n):
            for e in divs(n//h):
                norm=F(jordan(h,1),q**(n-n//(h*e)))
                K+=norm*jordan(e,2)*F(q,q-1)
                if e>1:S+=4*norm*jordan(e,1)*e
        T=1-sum(F(e,q**(n-n//e)) for e in divs(n) if e>1)
        A=F(0)
        for d in divs(n):
            k=n//d
            A+=F(q,q-1)*p[k]*k*sum(
                F(jordan(h,1),(d//h)*q**(n-d//h)) for h in divs(d))
        assert K<=2*T and A+S<=F(q-1,2*q),(n,q,K,T,A,S)
    print("Uniform bounds for 252 dimensions n=4..255 passed with the field cutoffs in the note")
    assert 8*256**5*F(11,4)**48*100 < 2**128
    print("Large-dimension estimate at n=256 passed")

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    test_large()
    for n,qs in [(4,[4,5,7,8,9]),(5,[3,4,5]),(6,[3,4,5]),(7,[3]),(8,[3])]:
        for q in qs:census(q,n)
    print("All 13 small determinant-slice counts passed")
