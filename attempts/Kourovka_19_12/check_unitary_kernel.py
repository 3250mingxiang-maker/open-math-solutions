"""Round 5. Two separate tests for the unitary character calculation.
(1) Modular TV Fourier transform and dual Jacobi-Trudi on cyclic classes.
(2) Exact rational Hall-Littlewood branching on the 1-primary alphabet.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'): os.environ[k]='2'
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, factorial, lcm, isqrt, gcd
import numpy as np
from random import Random

stats=Counter()
rng=Random(191205)

@lru_cache(None)
def parts(n,hi=100):
    if not n:return ((),)
    return tuple((i,)+p for i in range(min(n,hi),0,-1) for p in parts(n-i,i))

def transpose(p):
    return tuple(sum(v>=j for v in p) for j in range(1,1+max(p,default=0)))

def nz(p): return sum(i*v for i,v in enumerate(p))

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def primitive_root(p):
    k=p-1; factors=[]
    for d in range(2,isqrt(k)+1):
        if k%d==0:
            factors.append(d)
            while k%d==0:k//=d
    if k>1:factors.append(k)
    return next(z for z in range(2,p) if all(pow(z,(p-1)//t,p)!=1 for t in factors))

def pluspoly(a,b,c,mod):
    for p,v in b.items(): a[p]=(a.get(p,0)+c*v)%mod
    return a

def mulpoly(a,b,mod):
    z={}
    for p,v in a.items():
        for t,u in b.items():
            key=tuple(sorted(p+t))
            z[key]=(z.get(key,0)+u*v)%mod
    return z

def mod_kernel(q,n,mod,cap=None):
    def order(d): return q**d-(-1)**d
    assert prime(mod) and (mod-1)%lcm(*(order(d) for d in range(1,n+1)))==0
    root=primitive_root(mod)
    # Root and dual orbit representatives in groups of order q^a - (-1)^a.
    orbits=[]; inv={}
    for d in range(1,n+1):
        seen={}
        for a in range(order(d)):
            if a in seen:continue
            s=a; orb=[]
            while s not in seen:
                orb.append(s);seen[s]=a;s=-q*s%order(d)
            if len(orb)==d:orbits.append((d,a))
        for e,a in orbits:
            if e==d:inv[d,a]=(d,seen[-a%order(d)])
        assert sum(e for e,a in orbits if d%e==0)==order(d)
    def labels(total,start=0):
        if not total: yield ();return
        for i in range(start,len(orbits)):
            p=orbits[i]
            if p[0]>total:break
            for tail in labels(total-p[0],i):yield (p,)+tail
    basis=list(labels(n))
    assert len(basis)==(q+1)*q**(n-1)
    if cap: basis=rng.sample(basis,cap)
    rev=[tuple(sorted(inv[p] for p in x)) for x in basis]
    one={():1}
    @lru_cache(None)
    def power(orb,m):
        d,u=orb;r=d*m
        s=(-1)**(d*(m-1))
        out={}
        for e,v in orbits:
            if r%e:continue
            w=pow(root,(mod-1)//order(d),mod)
            # Dual extension via the norm, using coherent roots in every M_r.
            coeff=sum(pow(w,(s*u*v*(-q)**i*(order(r)//order(e)))%order(d),mod) for i in range(e))
            out[((e,v),)*(r//e)]=((-1)**(r-1)*coeff)%mod
        return out
    @lru_cache(None)
    def elem(orb,l):
        if l<0:return {}
        if l==0:return one
        z={}
        for i in range(1,l+1):
            pluspoly(z,mulpoly(power(orb,i),elem(orb,l-i),mod),(-1)**(i-1),mod)
        return {x:(v*pow(l,-1,mod))%mod for x,v in z.items() if v}
    @lru_cache(None)
    def schur(orb,p):
        # Determinant in elementary functions, subset DP for the column permutation.
        t=transpose(p); L=len(t)
        a={0:one}
        for i,h in enumerate(t):
            new={}
            for mask,z in a.items():
                for j in range(L):
                    if mask>>j&1: continue
                    y=elem(orb,h-i+j)
                    if y:pluspoly(new.setdefault(mask|(1<<j),{}),mulpoly(z,y,mod),(-1)**((mask>>j).bit_count()),mod)
            a=new
        return a[(1<<L)-1]
    @lru_cache(None)
    def answer(sig):
        # 1/(1-t) times the finite product (17) through required degree.
        a=[1]*(1+(n-1)//2)
        for d,x,y in sig:
            Q=q**d; eps=(-1)**d
            b=[0]*len(a)
            for k in range(min(x,y)+1):
                V=(Q-eps)*Q**(k-1) if k else 1
                for u in range(1+int(x>k)):
                    for v in range(1+int(y>k)):
                        v0=V*(-1)**(u+v); shift=d*(k+u+v)
                        for i in range(len(a)-shift):b[i+shift]+=a[i]*v0
            a=b
        return [t%mod for t in a]
    cnt=[Counter(x) for x in basis]
    def pair(i,j):
        x,y=cnt[i],cnt[j]
        return answer(tuple(sorted((p[0],x[p],y[p]) for p in x.keys()|y.keys())))
    expected=np.array([[pair(i,j) for j in range(len(basis))] for i in range(len(basis))],dtype=np.int64)
    for j in range(1+(n-1)//2):
        mat=np.zeros_like(expected[:,:,j])
        assert (mod-1)**2+mod<2**63
        for t in labels(j):
            C=Counter(t);C[(1,0)]+=0
            for row in product(*(parts(C[o]) for o in C)):
                poly=one
                for orb,shape in zip(C,row):
                    if orb==(1,0): shape=transpose((n-j,)+transpose(shape))
                    poly=mulpoly(poly,schur(orb,shape),mod)
                x=np.array([poly.get(p,0) for p in basis],dtype=np.int64)
                y=np.array([poly.get(p,0) for p in rev],dtype=np.int64)
                mat=(mat+np.outer(x,y))%mod
                stats["schur_diagrams"]+=1
        assert np.array_equal(mat,expected[:,:,j]),(q,n,j,np.argwhere(mat!=expected[:,:,j])[:1])
        stats["kernel_coefficients"]+=len(basis)**2
    print("q",q,"N",n,"mod",mod,"cyclic polynomials",len(basis),"levels 0..",(n-1)//2,"OK",flush=True)

# Unipotent columns. For one degree-one character alphabet, restriction
# to X_(t-1) sends p_i to (-1)^(i-1) p_i, hence s_shape to s_(shape').
def branching_tables(q,n):
    t=F(-1,q)
    @lru_cache(None)
    def branch(a,k,weighted):
        b=a[1:]+(0,)
        if not a:return ()
        out=[]
        for raw in product(*(range(u,v+1) for u,v in zip(b,a))):
            if sum(a)-sum(raw)!=k: continue
            p=tuple(i for i in raw if i)
            w=F(1)
            if weighted:
                for i in set(p):
                    if p.count(i)==a.count(i)+1:w*=1-t**p.count(i)
            out.append((p,w))
        return tuple(out)
    @lru_cache(None)
    def monomial(a,mu,hall):
        if not mu:return int(not a)
        return sum(w*monomial(b,mu[1:],hall) for b,w in branch(a,mu[0],hall))
    def signed(label):
        # Triangular change from monomials to P_mu at t=-1/q.
        shapes=parts(sum(label))
        coeff={}
        for mu in shapes:
            v=monomial(transpose(label),mu,False)
            assert monomial(mu,mu,True)==1
            coeff[mu]=v-sum(w*monomial(a,mu,True) for a,w in coeff.items())
        result={mu:v*(-q)**nz(mu) for mu,v in coeff.items()}
        assert all(F(z).denominator==1 for z in result.values())
        return result
    table={s:signed(s) for m in range(n+1) for s in parts(m)}
    for l,row in table.items():
        N=sum(l)
        hooks=[v+transpose(l)[j]-i-j-1 for i,v in enumerate(l) for j in range(v)]
        degree=F((-1)**(N//2+nz(l))*q**nz(transpose(l))*prod(q**a-(-1)**a for a in range(1,N+1)),
                 prod(q**a-(-1)**a for a in hooks))
        assert row[(1,)*N]==degree
        stats["signed_degrees"]+=1
    return table

def gu_centralizer(q,T):
    return q**sum(v*v for v in transpose(T))*prod(1-F(1,(-q)**i) for m in Counter(T).values() for i in range(1,m+1))

def hall_coeff(q,T,B):
    # Subspaces of ker(T-I), classified by intersection with the flag
    # ker(T-I) intersect im(T-I)^i. B is the prescribed quotient.
    a=transpose(T);b=transpose(B)
    if len(b)>len(a):return 0
    b=b+(0,)*(len(a)-len(b))
    u=[s-v for s,v in zip(a,b)]
    z=-q; c=1
    for i,k in enumerate(u):
        nxt=a[i+1] if i+1<len(a) else 0
        m=a[i]-nxt
        if k<0 or k>m:return 0
        c*=z**(k*(nxt-sum(u[i+1:])))
        c*=prod(F(z**(m-j)-1,z**(k-j)-1) for j in range(k))
    assert F(c).denominator==1
    return c

@lru_cache(None)
def lr(l,m,v):
    """Count Littlewood-Richardson tableaux directly by reading words."""
    if len(m)>len(l) or any(a>b for a,b in zip(m,l)):return 0
    m=m+(0,)*(len(l)-len(m))
    cells=[(i,j) for i in range(len(l)) for j in reversed(range(m[i],l[i]))]
    N=len(v); counts=[0]*N; data={}
    def rec(k):
        if k==len(cells):return 1
        i,j=cells[k]; tot=0
        for t in range(N):
            if counts[t]==v[t] or t and counts[t]>=counts[t-1]:continue
            if data.get((i,j+1),N)<t or data.get((i-1,j),-1)>=t:continue
            data[i,j]=t;counts[t]+=1
            tot+=rec(k+1)
            counts[t]-=1;del data[i,j]
        return tot
    return rec(0)

def fixed_space(q,N):
    A=branching_tables(q,N)
    C={p:gu_centralizer(q,p) for p in A}
    for n in range(2,N+1):
        for r in range(1,n):
            I=(1,)*(n-r)
            for B in parts(r):
                cols=transpose(B)
                terms={T:hall_coeff(q,T,B) for T in parts(n)}
                terms={T:v for T,v in terms.items() if v}
                if cols[0]<=n-r:
                    D=transpose((n-r,)+cols)
                    assert terms[D]==1 and [T for T in terms if len(T)<=n-r]==[D]
                    stats["fixed_space_pivots"]+=1
                else:assert all(len(T)>n-r for T in terms)
                for l in parts(n):
                    left=sum(h*A[l][T]/C[T] for T,h in terms.items())
                    right=sum(lr(l,m,v)*A[m][I]*A[v][B] for m in parts(n-r) for v in parts(r))/(C[I]*C[B])
                    assert left==right,(q,n,l,r,B,left,right)
                    stats["hall_schur_equalities"]+=1
    print("q",q,"unipotent recurrence through",N,"OK",flush=True)

def local():
    for q in (2,3,4,5,7,8,9,11):
        for d in range(1,7):
            Q=q**d;eps=(-1)**d
            for r in range(2,9):
                T=F(1,(-q)**(r*d))
                for a,b in product(range(9),repeat=2):
                    terms=[(1 if not i else (Q-eps)*Q**(i-1))*T**i*
                           (1-T)**(int(a>i)+int(b>i)) for i in range(min(a,b)+1)]
                    if T<0:
                        assert all(abs(y)<=abs(x)*F(3,8) for x,y in zip(terms,terms[1:]))
                        assert sum(terms)>=1-F(Q+1,Q**r)
                    else:assert sum(terms)>=(1-T)**2
                    stats['positive_local_factors']+=1

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    for row in [(2,7,297991),(2,9,866256931,100),(3,6,888161),(4,5,6795751,160)]:mod_kernel(*row)
    for q in (2,3,4,7):fixed_space(q,9)
    local()
    print(dict(stats))
    print("All Fourier, character and rational kernel checks passed.")

