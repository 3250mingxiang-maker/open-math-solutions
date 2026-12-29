"""Round 5. Full/special/projective counts and multiset changes.
Pure Python, rational arithmetic; no library of group data.
"""
from functools import lru_cache
from math import gcd,prod
from fractions import Fraction as F
from random import Random
from collections import Counter
from pathlib import Path
from check_unitary_matrices import HermitianField
from check_companions import divmod_poly

rng=Random(19120504)
stat=Counter()

@lru_cache(None)
def parts(n,hi=100):
    if not n:return ((),)
    return tuple((i,)+p for i in range(min(n,hi),0,-1) for p in parts(n-i,i))

def transpose(p):
    return tuple(sum(v>=j for v in p) for j in range(1,1+max(p,default=0)))

def class_counts(nmax):
    # Full label series: product over exponent i, one self-dual polynomial
    # recording all prime multiplicities at exponent i.
    k=[1]+[0]*nmax
    for i in range(1,nmax+1):
        k=[sum(k[n-i*j]*(3*2**(j-1) if j else 1) for j in range(n//i+1)) for n in range(nmax+1)]
    def split(n):return k[n//3] if n%3==0 else 0
    def sl(n):return (k[n]+2*split(n))//3
    def proj(n):
        if n%3:return sl(n)
        return (sl(n)+2*split(n)+2*(sl(n//3)+2*split(n//3)))//3
    # Independent direct decompositions into unitary primes and partitions.
    # Count ordinary full classes, all determinant-one labels, split labels and
    # sum their reciprocal centralizers to check exhaustiveness in every dimension.
    field=HermitianField(2)
    primes=[];types=[]
    for d in range(1,nmax+1):
        for p in field.polynomials(d):
            if any(not divmod_poly(field,p,a)[1] for a in primes if 2*(len(a)-1)<=d):continue
            primes.append(p)
            determinant=1
            for m in range(1,nmax//d+1):
                determinant=field.M[p[0]][determinant]
                for partition in parts(m):
                    mult=Counter(partition)
                    C=F(2**(d*sum(t*t for t in transpose(partition))))*prod(
                        1-F(1,(-2)**(d*j)) for a in mult.values() for j in range(1,a+1))
                    assert C.denominator==1
                    types.append((d*m,p,determinant,all(t%3==0 for t in partition),C.numerator))
    types.sort()
    for l in range(1,nmax+1):
        assert sum(len(p)-1 for p in primes if l%(len(p)-1)==0)==2**l-(-1)**l
    # A product over primes: choose at most one partition per prime.
    for n in range(1,nmax+1):
        tot=det_one=sp=0
        mass=F(0)
        def extend(start,dim,det,issplit,C,used):
            nonlocal tot,det_one,sp,mass
            if dim==0:
                tot+=1
                if det==1:
                    det_one+=1
                    sp+=issplit
                    mass+=F(1,C)
                return
            for i in range(start,len(types)):
                z,p,h,split1,c=types[i]
                if z>dim:break
                if p in used:continue
                extend(i+1,dim-z,field.M[h][det],issplit and split1,C*c,used|{p})
        extend(0,n,1,True,1,set())
        assert (tot,det_one,sp,mass)==(k[n],sl(n),split(n),F(1,3)),(n,tot,det_one,sp,mass)
        stat["class_labels"]+=tot
        print("n",n,"full",tot,"det-one labels",det_one,"split",sp,"projective",proj(n),"mass",mass)
    log=Path("unitary_binary.log")
    if log.exists():
        for line in log.read_text(encoding="utf-8-sig").splitlines():
            row=line.split()
            n=int(row[1])
            if n>nmax:continue
            assert row[-1]=="passed" and (int(row[4]),int(row[6]),int(row[9]),int(row[11]),int(row[13]))==(
                sl(n),split(n),proj(n),proj(n),proj(n)**2)
            stat['log_rows']+=int(row[13]);stat['log_dimensions']+=1

def delta(mark,mu):
    out=Counter()
    for p,a in enumerate(mark):
        if a:
            out[p,a]-=sum(mu)
            for l in mu:out[p,a*l]+=1
    return out

def run_counts(X):
    # Read the chain of invariant factors from column-length changes, without
    # expanding the long lists (the proof uses very large multiplicities).
    cuts={0}
    stack=[]
    for p in range(3):
        k=0; col=[]
        for a,c in sorted(((a,t) for (u,a),t in X.items() if u==p and t),reverse=True):
            assert c>0
            k+=c;col.append((k,a));cuts.add(k)
        stack.append(col)
    keys=sorted(cuts); counts={}
    for l,h in zip(keys,keys[1:]):
        label=tuple(next((a for k,a in col if k>=h),0) for col in stack)
        counts[label]=h-l
    return counts

def applied(X,change):
    Y=X.copy();Y.update(change)
    return +Y if all(v>=0 for v in Y.values()) else None

def label(mark,m):
    return Counter({(p,a):m for p,a in enumerate(mark) if a})

def cost(X):
    return sum(max((a for (u,a),k in X.items() if p==u and k),default=0) for p in range(3))

def weights(X):
    # Three degree-one primes permuted by norm-one scalars at q=2.
    h=3 if all(X[(p+1)%3,a]==x for (p,a),x in X.items()) else 1
    e=gcd(3,*(a for (p,a),x in X.items() if x))
    return e*h

def addition(A,B):
    C=A.copy();C.update(B);return C

def charge_test(M,mu,R,T,initial):
    # Work in elementary divisors, accepting every inverse step that
    # still has degree <= M. A failed inverse is the desired slack.
    L=max(mu);b=sum(mu);J=2*b+2
    H=J**(M+2)
    p=next(p for p in range(3) if R[p]!=T[p])
    a,d=R[p],T[p]; target=max(a,d)*L
    P=tuple(max(i,j) for i,j in zip(R,T))
    large=H*100*b
    X=addition(label(R,large),label(T,large))
    X.update(label(P,large))
    if target+sum(P)-P[p]<=M:X[p,target]+=initial
    assert cost(X)<=M
    base=delta(R,mu)
    original=+X; edits=Counter()
    editsPer=0
    def test(mark,times):
        nonlocal X,editsPer
        # Verify batches by signed changes. A linear path attains its most
        # restrictive count at an endpoint. Binary search the first failed test.
        forward=delta(mark,mu); move=forward.copy();move.subtract(base)
        def shift(n):return Counter({t:n*v for t,v in move.items()})
        def ok(n):
            if not n:return True
            V=applied(X,shift(n))
            return V is not None and cost(V)<=M
        if ok(times) and ok(1):
            assert applied(X,forward) is not None
            assert applied(applied(X,shift(times-1)),forward) is not None
            X=applied(X,shift(times));edits.update(shift(times));editsPer+=times
            return True
        l,h=0,times if ok(1) else 1
        while l+1<h:
            k=(l+h)//2
            if ok(k):l=k
            else:h=k
        assert ok(l) and not ok(l+1)
        W=applied(X,shift(l));Y=applied(W,forward)
        assert Y is not None
        reverse=Y.copy();reverse.subtract(base)
        assert any(t<0 for t in reverse.values()) or cost(reverse)>M
        edits.update(shift(l));edits.update(forward)
        back=Y.copy();back.subtract(edits)
        assert back==original
        c0,c1=run_counts(original),run_counts(Y)
        assert all(abs(c0.get(t,0)-c1.get(t,0))<=2*sum(abs(z) for z in edits.values()) for t in c0.keys()|c1.keys())
        stat['failed_predecessors']+=1
        stat['nontrivial_paths']+=int(l+editsPer>0)
        return False
    if X[p,target]<H:
        if not test(T,H):return
        assert X[p,target]>=H
    for k in range(M+2,1,-1):
        assert X[p,target]>=J**k and target>a
        if not test(tuple(target if j==p else 0 for j in range(3)),J**(k-1)):return
        target*=L
    raise AssertionError("degree bound should force failure")

def marks():
    for b in range(2,13):
        for mu in parts(b):
            if min(mu)<2 or b-len(mu)<2:continue
            for v in range(1,6):
                for w in range(1,6):
                    for R,T in [((v,0,0),(0,w,0)),((v,v,v),(w,0,0)),((v,0,0),(w,0,0))]:
                        if R==T:continue
                        M=max(12,3*v+max(0,w-v))
                        for initial in (0,2,(2*b+2)**(M+2)):charge_test(M,mu,R,T,initial)
                for R in ((v,0,0),(v,v,v)):
                    X=label(R,1000)
                    for a in range(1,6):
                        for i in range(3):
                            if rng.randrange(3)==0:X[i,a]+=rng.randrange(1,13)
                    Y=applied(X,delta(R,mu))
                    assert Y and weights(X)==weights(Y)
                    assert sum(a*v for (p,a),v in X.items())==sum(a*v for (p,a),v in Y.items())
                    stat['weights']+=1
    print("Contested-mark replacement checks passed.")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    class_counts(10)
    marks()
    print(dict(stat))

