"""Exact single-vector test for the least-class question, Section 11.

The cases here use at most three letters. All products are over small prime
fields. The only independent inputs are the prime and the number of letters.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,combinations_with_replacement,product
from math import factorial
from time import perf_counter
import numpy as np

def sort(s):return ''.join(sorted(s))
def zeros(m,n):return np.zeros((m,n),dtype=np.uint8)

@cache
def lyndon(w):
    return all(w<w[i:] for i in range(1,len(w)))

@cache
def split(w):
    i=next(i for i in range(1,len(w)) if lyndon(w[i:]))
    return w[:i],w[i:]

@cache
def expansion(w):
    # Ordinary integer coefficients of a bracket in the tensor algebra.
    if len(w)==1:return {w:1}
    a,b=split(w)
    E=Counter()
    for x,i in expansion(a).items():
        for y,j in expansion(b).items():
            E[x+y]+=i*j
            E[y+x]-=i*j
    return {s:c for s,c in E.items() if c}

def lie_basis(alphabet,d):
    # Explicit independence and a PBW dimension check through degree d.
    letters=[[] for _ in range(d+1)]
    hilbert=[1]+[0]*d
    for n in range(1,d+1):
        for t in product(alphabet,repeat=n):
            w=''.join(t)
            if not lyndon(w):continue
            E=expansion(w)
            assert min(E)==w and E[w]==1
            letters[n].append(w)
            for j in range(n,d+1):
                hilbert[j]+=hilbert[j-n]
        assert hilbert[n]==len(alphabet)**n
    expansion.cache_clear()
    return letters

class Test:
    def __init__(self,p,k):
        assert p in (3,5,7) and 1<=k<=3
        self.p=p
        self.q=q=p-1
        self.abc='xyz'[:k]
        self.top=''.join(x*q for x in self.abc)
        self.lie=lie_basis(self.abc,len(self.top)-q+1)
        self.D={'':1}
        self.M={}
        self.R={'':np.ones((1,1),dtype=np.uint8)}
        self.block={}

    def mul(self,A,B):
        assert A.shape[1]==B.shape[0] and A.shape[1]<=1600
        if not A.size or not B.size:return zeros(len(A),B.shape[1])
        return (np.einsum('ij,jk->ik',A,B,dtype=np.uint16,optimize=False)%self.p).astype(np.uint8)

    def reduce(self,A,m):
        p=self.p
        if not A or m==0:return np.eye(m,dtype=np.uint8)
        assert m<=1600
        A=np.vstack(A)
        H=A.copy()
        piv=[]
        for j in range(m):
            n=len(piv)
            idx=np.flatnonzero(H[n:,j])
            if not len(idx):continue
            H[[n,n+idx[0]]]=H[[n+idx[0],n]]
            H[n]=H[n]*pow(int(H[n,j]),-1,p)%p
            v=(p-H[:,j:j+1])%p
            v[n]=0
            H[:,j:]=(H[:,j:]+v*H[n,j:])%p
            piv.append(j)
        assert not H[len(piv):].any()
        assert np.array_equal(H[:len(piv),piv],np.eye(len(piv),dtype=np.uint8))
        keep=sorted(set(range(m)).difference(piv))
        R=zeros(m,len(keep))
        R[keep]=np.eye(len(keep),dtype=np.uint8)
        R[piv]=(p-H[:len(piv),keep])%p
        assert not self.mul(A,R).any()
        return R

    @cache
    def action(self,b,u,raw):
        """Right multiplication by the bracket u, from reduced degree b."""
        w=sort(b+u)
        if len(u)==1:
            sl=self.block[w,u]
            if not raw:return self.R[w][sl]
            r=zeros(self.D[b],self.M[w])
            r[:,sl]=np.eye(self.D[b],dtype=np.uint8)
            return r
        x,y=split(u)
        def ab(x,y):
            return self.mul(self.action(b,x,False),self.action(sort(b+x),y,raw))
        return (ab(x,y)+self.p-ab(y,x))%self.p

    @cache
    def norm(self,B,h):
        """Sum over h ordered nonempty blocks of the tuple of Lie factors.
        Select the last block, whose internal order is the given one.
        """
        if not B:
            assert h==0
            return self.R['']
        p=self.p
        w=sort(''.join(B))
        raw=(h==self.q)
        z=zeros(1,self.M[w] if raw else self.D[w])
        for n in range(1 if h>1 else len(B),len(B)-h+2):
            for end,c in Counter(combinations(B,n)).items():
                if c%p==0:continue
                A=list(B)
                for u in end:A.remove(u)
                t=self.norm(tuple(A),h-1)
                b=sort(''.join(A))
                for i,u in enumerate(end):
                    t=self.mul(t,self.action(b,u,raw and i==n-1))
                    b=sort(b+u)
                z=(z+(c%p)*t)%p
        return z

    def bags(self,n,t,j=1,start=0,w=''):
        if not t:
            if not n:yield ()
            return
        for h in range(j if t>1 else n,n//t+1):
            for i in range(start if h==j else 0,len(self.lie[h])):
                u=self.lie[h][i]
                v=w+u
                if any(v.count(x)>self.q for x in self.abc):continue
                for rest in self.bags(n-h,t-1,h,i,v):
                    yield (u,)+rest

    def run(self):
        q=self.q
        m=len(self.top)
        for n in range(1,m+1):
            weights=[''.join(t) for t in combinations_with_replacement(self.abc,n)
                     if max(t.count(x) for x in self.abc)<=q]
            for w in weights:
                j=0
                for x in self.abc:
                    d=self.D[w.replace(x,'',1)] if x in w else 0
                    self.block[w,x]=slice(j,j+d)
                    j+=d
                self.M[w]=j
            rows=defaultdict(list)
            for a in range(q,min(n+1,m),q):
                for bag in self.bags(n,a):
                    w=sort(''.join(bag))
                    r=self.norm(bag,q)
                    if r.any():rows[w].append(r)
            for w in weights:
                R=self.reduce(rows[w],self.M[w])
                self.R[w]=R
                self.D[w]=R.shape[1]
            if n==m:
                t=self.norm(tuple(self.top),q)
                r=self.mul(t,self.R[self.top])
                print('  full words',factorial(m)//factorial(q)**len(self.abc),
                      'raw',self.M[self.top],'retained',self.D[self.top],
                      'target nonzeros',np.count_nonzero(t),'->',np.count_nonzero(r),flush=True)
                self.norm.cache_clear()
                self.action.cache_clear()
                return bool(r.any())

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    for p,k,want in [(3,2,False),(5,2,True),(7,2,True),(5,3,False)]:
        start=perf_counter()
        print('Testing p',p,'k',k,flush=True)
        found=Test(p,k).run()
        assert found==want
        print('PASS, survives =',found,'seconds',round(perf_counter()-start,2),flush=True)
