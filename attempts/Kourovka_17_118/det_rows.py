"""Generate constraints for the search over reversal-even determinant tensors.
All letters below are codes 0,1,2 for x,y,z. First derivatives of unipotent
substitutions reduce the list of candidate rows.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[key]='1'
from itertools import product,permutations,combinations_with_replacement
from functools import cache
from collections import Counter,defaultdict
from math import factorial,prod
from time import perf_counter
import sys, json, gzip
import numpy as np
from pathlib import Path

@cache
def ly(w):
    return all(w<w[t:] for t in range(1,len(w)))
@cache
def split(w):
    i=next(t for t in range(1,len(w)) if ly(w[t:]))
    return w[:i],w[i:]
@cache
def br(x,y):
    if x==y:return {}
    if x>y:return {w:7-c for w,c in br(y,x).items()}
    if len(x)==1 or split(x)[1]>=y:return {x+y:1}
    a,b=split(x)
    r=Counter()
    for A,B,s in ((a,b,1),(b,a,-1)):
        for w,c in br(B,y).items():
            for u,d in br(A,w).items():r[u]+=s*c*d
    return {w:c%7 for w,c in r.items() if c%7}
@cache
def deriv(u,x,y):
    if len(u)==1:return {y:1} if u==x else {}
    a,b=split(u)
    r=Counter()
    for v,c in deriv(a,x,y).items():
        for t,d in br(v,b).items():r[t]+=c*d
    for v,c in deriv(b,x,y).items():
        for t,d in br(a,v).items():r[t]+=c*d
    return {w:c%7 for w,c in r.items() if c%7}
@cache
def wt(w):
    return tuple(w.count(h) for h in '012')
@cache
def words(v):
    if min(v)<0:return []
    if sum(v)==0:return ['']
    return [str(i)+r for i in range(3) if v[i] for r in words(shift(v,i,-1))]
def shift(w,i,t):return w[:i]+(w[i]+t,)+w[i+1:]
@cache
def factors(w):
    a=sum(w)
    if a==0:return ()
    return tuple(s for s in words(w) if ly(s))
@cache
def choices(n,v):
    out=[]
    if n==sum(v):return factors(v)
    for i in range(min(n,v[0])+1):
        for j in range(max(0,n-i-v[2]),min(n-i,v[1])+1):
            out.extend(factors((i,j,n-i-j)))
    return sorted(out)
def bags(P,w,prev=''):
    if not P:
        for c in words(w):yield (c,)
        return
    for x in choices(P[0],w):
        if len(prev)==P[0] and x<prev:continue
        t=wt(x)
        for r in bags(P[1:],tuple(a-b for a,b in zip(w,t)),x):yield (x,)+r
def parts(n,k,low=1):
    if k==0:
        if n==0:yield ()
        return
    for i in range(low,n//k+1):
        for rest in parts(n-i,k-1,i):yield (i,)+rest
@cache
def cost1(w):
    if len(w)==1:return 1
    a,b=split(w)
    return 2*cost1(a)*cost1(b)
@cache
def size1(w):
    # Prefer short expansions if possible. An iterated adjoint
    # of one letter has binomial coefficients.
    if len(w)==1:return 1
    a,b=split(w)
    if len(a)==1:
        j=1
        while len(b)>1 and split(b)[0]==a:
            j+=1;b=split(b)[1]
        return (j+1)*size1(b)
    return 2*size1(a)*size1(b)
def cost(bag):
    return prod(size1(u) for u in bag[:-1])*720//prod(factorial(i) for i in Counter(bag[:-1]).values())
def rule(bag,x,y,idx):
    out=Counter()
    F=bag[:-1];tail=bag[-1]
    for i,w in enumerate(F):
        for u,c in deriv(w,x,y).items():
            v=list(F)
            v[i]=u
            key=tuple(sorted(v,key=lambda u:(len(u),u)))+(tail,)
            out[idx[key]]+=c
    for i,c in enumerate(tail):
        if c==x:out[idx[F+(tail[:i]+y+tail[i+1:],)]]+=1
    return {j:c%7 for j,c in out.items() if c%7}
def solve(n,P,detail=False):
    a=P.count(1);b=P.count(2)
    W=(6-a,6-b,6-b)
    T=P[a+b:]
    L=sorted(bags(T,W),key=cost,reverse=True)
    idx={z:i for i,z in enumerate(L)}
    assert len(idx)==len(L)
    import ctypes as ct
    lib=ct.CDLL(str(Path('det7.dll').resolve()))
    N=len(L)
    if not N:return []
    e=np.zeros((N,N),dtype=np.uint8)
    M=np.zeros((128,N),dtype=np.uint8)
    ptr=lambda a:ct.c_void_p(a.ctypes.data)
    def perform():
        assert lib.echelon(128,N,ptr(e),ptr(M),None)>=0
        M.fill(0)
    count=0
    def insert(r):
        nonlocal count
        for i,v in r.items():M[count,i]=v
        count+=1
        if count==128:
            perform();count=0
    # Differentiating an off-weight input gives a homogeneous constraint.
    pairs=[(2,1),(1,2)]
    if not b:pairs+=[(1,0),(2,0)]
    if not a:pairs+=[(0,1),(0,2)]
    for x,y in pairs:
        if W[y]==0:continue
        u=shift(shift(W,x,1),y,-1)
        for bag in bags(T,u):insert(rule(bag,str(x),str(y),idx))
    if count:perform()
    piv=set(np.flatnonzero(e.diagonal()))
    out=[('0',)*a+('12',)*b+r for j,r in enumerate(L) if j not in piv]
    if detail:print(' ',P,len(L),len(out),sum(cost(b) for b in out),flush=True)
    return out
def clear():
    for f in [split,br,deriv,ly,words,wt,factors,choices,size1]:f.cache_clear()
def path(n):return 'sym'+str(n)+'.json.gz'
def generate(n,detail=False):
    start=perf_counter()
    L=[]
    for P in parts(n,6):
        L.extend(solve(n,P,detail))
        clear()
    with gzip.open(path(n),'wt',encoding='ascii') as f:json.dump(L,f,separators=(',',':'))
    print('prefix',n,'rows',len(L),'expansion estimate',sum(cost(b) for b in L),'time',round(perf_counter()-start,2),flush=True)
    clear()
if __name__=='__main__':
    for n in ([int(sys.argv[1])] if len(sys.argv)>1 else range(6,19,2)):generate(n,len(sys.argv)>1)

