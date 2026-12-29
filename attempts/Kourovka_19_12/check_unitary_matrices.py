"""Exact finite-field tests for UC §6 and unitary_growth §3. No numerical libraries."""
from collections import Counter
from itertools import product
from random import Random
from check_rank_two import Field, eye
from check_companions import pmul, add, divmod_poly, tc, krylov
from check_cyclic_orientation import tr

stats=Counter()
rng=Random(191205)

class HermitianField(Field):
    def __init__(self,q):
        # A quadratic extension of the existing prime-power implementation.
        g=Field(q)
        self.q=q*q
        self.F=tuple(range(q*q))
        self.nz=self.F[1:]
        A,M,N=g.A,g.M,g.N
        b,c=next((b,c) for b in g.F for c in g.nz if all(
            A[A[M[x][x]][M[x][b]]][c] for x in g.F))
        def plus(x,y):
            return A[x%q][y%q]+q*A[x//q][y//q]
        def mul(x,y):
            i,j=x%q,x//q
            k,l=y%q,y//q
            return A[M[i][k]][M[N[c]][M[j][l]]]+q*A[A[M[i][l]][M[j][k]]][M[N[b]][M[j][l]]]
        self.A=[[plus(x,y) for y in self.F] for x in self.F]
        self.M=[[mul(x,y) for y in self.F] for x in self.F]
        self.N=[self.A[x].index(0) for x in self.F]
        self.I=[None]+[self.M[x].index(1) for x in self.nz]
        self.bar=[A[x%q][M[N[b]][x//q]]+q*N[x//q] for x in self.F]
        self.omega=[x for x in self.nz if self.M[x][self.bar[x]]==1]
        assert len(self.omega)==q+1
        for x in self.F:
            assert self.bar[self.bar[x]]==x
            z=1
            for _ in range(q): z=mul(z,x)
            assert z==self.bar[x]
        self.base=q
    def conj(self,T):
        return [[self.bar[v] for v in row] for row in T]
    def isometry(self,A,G):
        return self.mm(tr(A),self.mm(G,self.conj(A)))==G
    def tensor(self,A,B):
        return [[self.M[a][b] for a in row for b in line] for row in A for line in B]
    def dual(self,p):
        return tuple(self.M[p[0]][self.bar[a]] for a in p[::-1])
    def polynomials(self,d):
        for a in self.omega:
            for seq in product(self.F,repeat=(d-1)//2):
                left=(a,)+seq
                last=tuple(self.M[a][self.bar[t]] for t in reversed(left))
                if d%2:
                    yield left+last
                else:
                    for j in self.F:
                        if self.M[a][self.bar[j]]==j:
                            yield left+(j,)+last

def coprime(f,p,q):
    while q: p,q=q,divmod_poly(f,p,q)[1]
    return len(p)==1

def realize(f,p,q):
    """Column companion; G_ij=(A^i v,A^j v) with the first variable linear."""
    d=len(p)-1
    assert len(p)==len(q) and f.dual(p)==p and f.dual(q)==q and coprime(f,p,q)
    A,M,N=f.A,f.M,f.N
    beta=M[q[0]][f.I[p[0]]]
    c=A[beta][N[1]] if beta!=1 else next(t for t in f.nz if f.bar[t]==N[t])
    u=int(beta!=1)
    L=tuple(M[t][f.I[c]] for t in add(f,p,q,N[1]))
    assert L and L[0] == N[M[u][p[0]]] and coprime(f,L,p)
    # Expand L/P at infinity, using the recurrence including the constant term.
    moments=[u]
    for i in range(1,d+1):
        a=L[d-i] if d-i<len(L) else 0
        for j in range(1,i):
            a=A[a][N[M[p[d-j]][moments[i-j]]]]
        moments.append(a)
    G=[[moments[i-j] if i>=j else f.bar[moments[j-i]] for j in range(d)] for i in range(d)]
    X=tr(tc(f,p))
    assert G==tr(f.conj(G)) and f.rank(G)==d and f.isometry(X,G)
    vf=[moments[:d]]+[[0]*d for _ in range(d-1)]
    D=f.sub(eye(d),f.scale(N[c],vf))
    Y=f.mm(X,D)
    assert f.rank(f.sub(D,eye(d)))==1
    assert f.isometry(D,G) and f.isometry(Y,G)
    assert krylov(f,tr(Y),0)==q
    stats['rank_one']+=1
    stats['transvection']+=int(beta==1)
    return X,G,vf,L

def inflate(p,h):
    a=[0]*((len(p)-1)*h+1)
    a[::h]=p
    return tuple(a)

def transformed(f,p,L,F):
    # Compute homogeneous substitution using powers of numerator and denominator.
    T=add(f,p,L)
    out=(1,)
    denom=(1,)
    for a in reversed(F[:-1]):
        denom=pmul(f,denom,L)
        out=add(f,pmul(f,out,T),denom,a)
    return out

def product_check(f,p,q,z,Z,Gz,h):
    X,G,vf,L=realize(f,p,q)
    assert p[0]!=q[0]
    a,b=len(X),len(Z)
    H=f.tensor(Gz,G)
    base=f.tensor(eye(b),X)
    pert=f.sub(eye(a*b),f.tensor(f.sub(eye(b),Z),vf))
    assert f.isometry(pert,H)
    Y=f.mm(base,pert)
    assert f.isometry(Y,H)
    assert f.rank(f.sub(Y,base))==f.rank(f.sub(Z,eye(b)))
    R=krylov(f,tr(Y),0)
    assert R==transformed(f,p,L,z)
    assert len(R)==1+a*b and f.dual(R)==R
    assert all(i%h==0 or x==0 for i,x in enumerate(R))
    stats["unitary_substitution"]+=1
    stats["nontrivial_stabilizer"]+=int(h>1)
    return R

def main(q):
    f=HermitianField(q)
    cap={2:5,3:4,4:3,5:3,7:2,8:2,9:2}[q]
    pools={d:list(f.polynomials(d)) for d in range(1,cap+1)}
    for d,pool in pools.items():
        assert len(pool)==len(set(pool))==(q+1)*q**(d-1)
        assert all(f.dual(p)==p for p in pool)
        for p in pool:
            for a in pool:
                if coprime(f,p,a):
                    realize(f,p,a)
                    stats["exhaustive_coprime_pairs"]+=1
    # Arbitrary nonsingular cyclic Z (also with repeated roots), realized on its own form.
    def pair(d):
        while True:
            p=rng.choice(pools[d])
            a=rng.choice(pools[d])
            if p[0]!=a[0] and coprime(f,p,a):return p,a
    for h in range(1,q+2):
        if (q+1)%h: continue
        for d in range(1,min(3,cap,12//h)+1):
            for _ in range(3):
                p,a=[inflate(t,h) for t in pair(d)]
                for b in range(1,min(4,cap,36//(h*d))+1):
                    z,w=pair(b)
                    Z,Gz,_,_=realize(f,z,w)
                    product_check(f,p,a,z,Z,Gz,h)
                # Exhaust the rational decoding map through small degrees.
                _,_,_,L=realize(f,p,a)
                for b in range(1,min(3,cap)+1):
                    rs={transformed(f,p,L,z) for z in pools[b]}
                    assert len(rs)==len(pools[b])
                    assert all(f.dual(R)==R and len(R)==h*d*b+1 for R in rs)
                    stats["decoded_polynomials"]+=len(rs)
    print("q",q,"through degree",cap,"rank-one pairs cumulative",stats["exhaustive_coprime_pairs"],flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions required")
    for q in (2,3,4,5,7,8,9): main(q)
    print(dict(stats))
    print("All Hermitian matrix and polynomial tests passed.")

