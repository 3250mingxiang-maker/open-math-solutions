"""Class products in A_n, with conjugacy classes as vertices.
Only use NONZERO character sums as evidence of edges in modular mode.
The target convention is X Y contains C (equivalent to X^(-1) C meets Y).
"""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "NUMBA_NUM_THREADS"):
    os.environ[key] = "2"
from functools import lru_cache
from math import prod, factorial
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

P = 65537

@lru_cache(None)
def parts(n):
    if n == 0:
        return ((),)
    return tuple((a,) + b for a in range(n, 0, -1)
                 for b in parts(n-a) if not b or b[0] <= a)

def split(t):
    return all(d & 1 for d in t) and len(set(t)) == len(t)

def z(t):
    return prod(k**v * factorial(v) for k,v in Counter(t).items())

def transpose(t):
    return tuple(sum(k >= i for k in t) for i in range(1, t[0]+1)) if t else ()

def diag_hooks(t):
    return tuple(2*(a-i)+1 for i,a in enumerate(t,1) if a>=i)

def labels(n):
    return [(t,s) for t in parts(n) if (n-len(t))%2 == 0
            for s in ((1,-1) if split(t) else (0,))]

@lru_cache(None)
def _indices(n):
    return {p:i for i,p in enumerate(parts(n))}

def rim_matrix(n, k, rows):
    # beta numbers with n beads. Moving one bead k spaces to the left
    # removes a border strip. Height = number of beads crossed.
    I=[]; J=[]; V=[]
    pos = _indices(n-k)
    for i,r in enumerate(rows):
        a = [x+n-1-j for j,x in enumerate(r)] + list(range(n-len(r)-1,-1,-1))
        aset = set(a)
        for j in range(len(r)):
            b = a[j]-k
            if b < 0 or b in aset:
                continue
            u = j
            while u+1 < n and a[u+1] > b:
                u += 1
            tail = a[:j]+a[j+1:u+1]+[b]+a[u+1:]
            t = tuple(x-n+1+h for h,x in enumerate(tail) if x>n-1-h)
            I.append(i); J.append(pos[t]); V.append((-1)**(u-j))
    return csr_matrix((np.array(V,dtype=np.int64),(I,J)),shape=(len(rows),len(pos)))

def characters(n, rows, cols, mod):
    """Rim-hook recursion down columns, grouped by largest part.
    The full recursion tree for each parent is processed block by block.
    The caller uses exact int64 only for small n or reduces modulo mod.
    """
    if not n:
        return np.ones((1,1),np.int64)
    out = np.empty((len(rows),len(cols)),np.int64)
    groups = {}
    for i,t in enumerate(cols):
        groups.setdefault(t[0],[]).append(i)
    for k,idx in groups.items():
        tails = [cols[i][1:] for i in idx]
        b = characters(n-k, parts(n-k), tails, mod)
        block = rim_matrix(n,k,rows) @ b
        if mod:
            block %= mod
        if idx[-1]-idx[0]+1 == len(idx):
            out[:,idx[0]:idx[-1]+1] = block
        else:
            out[:,idx] = block
    return out

class ClassMath:
    def __init__(self, n, mod=P):
        self.n = n
        self.mod = mod
        assert 3 <= n < P
        assert mod == P or (mod == 0 and n <= 20)
        self.L = labels(n)
        self.q = len(self.L)
        self.types = [t for t,s in self.L if s>=0]
        self.R = [r for r in parts(n) if r>=transpose(r)]
        self.sun = {diag_hooks(r):i for i,r in enumerate(self.R) if r==transpose(r)}
        assert set(self.sun) == {t for t in self.types if split(t)}
        self.w = [1 if r==transpose(r) else 2 for r in self.R]
        self.A = characters(n,self.R,self.types,mod)
        self.typ = {t:i for i,t in enumerate(self.types)}
        self.idx = np.array([self.typ[t] for t,s in self.L])
        self.ord = factorial(n)
        self.degree = list(map(int,self.A[:,-1]))
        self.inv = [pow(d,-1,mod) if mod else self.ord//d for d in self.degree]
        self.factors = [a*b for a,b in zip(self.w,self.inv)]
        for t,i in self.sun.items():
            sgn = (-1)**((n-len(t))//2)
            assert (int(self.A[i,self.typ[t]])-sgn)%(mod or 2**62)==0
        if not mod:
            assert sum(a*d*d for a,d in zip(self.w,self.degree)) == self.ord
            for j,t in enumerate(self.types):
                assert sum(a*int(b)**2 for a,b in zip(self.w,self.A[:,j]))==z(t)
        else:
            assert sum(a*d*d for a,d in zip(self.w,self.degree))%mod == self.ord%mod

    def correction(self,x,y,c):
        ans = 0
        for i,j,k,conj in ((x,y,c,False),(x,c,y,True),(y,c,x,True)):
            t,s = self.L[i]
            u,v = self.L[j]
            if not s or u!=t: continue
            h = self.sun[t]
            e = (-1)**((self.n-len(t))//2)
            # The conjugated factor is the third position, not determined by
            # equality of the class labels. This term is adjusted below.
            ans += e*prod(t)*s*v*int(self.A[h,self.idx[k]])*self.inv[h] * (e if conj else 1)
        return ans

    def entry(self,x,y,c):
        """Twice the A_n Frobenius sum (times n! in exact mode)."""
        a,b,d = self.A[:,self.idx[x]], self.A[:,self.idx[y]], self.A[:,self.idx[c]]
        if self.mod:
            v = int(np.dot(a*b % self.mod, d*np.array(self.factors,dtype=np.int64) % self.mod))
        else:
            v = sum(int(u)*int(w)*int(z0)*f for u,w,z0,f in zip(a,b,d,self.factors))
        v += self.correction(x,y,c)
        if self.mod: return v % self.mod
        assert v>=0
        return v

    def loops(self):
        """Return rows C and columns X indicating certified edges X-X."""
        if not self.mod:
            return np.array([[bool(self.entry(x,x,c)) for x in range(self.q)]
                            for c in range(self.q)])
        p = self.mod
        assert len(self.R)*(p-1)**2 < 2**53
        # Binary64 is used only for exact integer products and sums <= 2^53.
        mat = self.A.astype(np.float64)
        other = (self.A**2 * np.asarray(self.factors)[:,None] % p).astype(np.float64)
        ans = np.empty((self.q,self.q),dtype=bool)
        for start in range(0,len(self.types),256):
            end = min(start+256,len(self.types))
            b = (mat[:,start:end].T @ other).astype(np.int64)%p
            lo,hi = self.idx.searchsorted([start,end])
            ans[lo:hi] = (b[self.idx[lo:hi]-start][:,self.idx]!=0)
            for x,(t,s) in enumerate(self.L):
                if not s: continue
                h = self.sun[t]
                e = (-1)**((self.n-len(t))//2)
                r = (e*prod(t)*self.inv[h])%p
                vec = b[:,self.idx[x]] + r*self.A[h,start:end]
                ans[lo:hi,x] = (vec[self.idx[lo:hi]-start]%p!=0)
                for c in (x,x+s):
                    if lo<=c<hi:
                        ans[c,x] = self.entry(x,x,c)!=0
        return ans

    def graph(self,c):
        return [[y for y in range(self.q) if self.entry(x,y,c)] for x in range(self.q)]
