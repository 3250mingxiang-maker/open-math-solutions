"""Finite probes of a fixed-width middle block for the two-letter equation."""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
import numpy as np
from itertools import combinations, product
from math import factorial
import random,sys

def balanced(a,b):
    for A in combinations(range(a+b),a):
        w=['y']*(a+b)
        for j in A:w[j]='x'
        yield ''.join(w)

def randrows(p,words,n=24,seed=10):
    q=p-1
    rng=random.Random(seed)
    inputs=['xy','yx']+[''.join(rng.choice('xy') for _ in range(rng.randrange(3,2*q+3))) for _ in range(n-2)]
    sub=sorted({w[i:j] for w in words for i in range(2*q+1) for j in range(i,2*q+1)})
    ix={w:i for i,w in enumerate(sub)}
    act={a:[] for a in 'xy'}
    for a in 'xy':
        for i in range(1,q+1):
            ids=[j for j,s in enumerate(sub) if s.endswith(i*a)]
            if not ids:continue
            act[a].append((np.array(ids),np.array([ix[sub[j][:-i]] for j in ids]),pow(factorial(i),-1,p)))
    norm=np.zeros((n,len(sub)),dtype=np.int32)
    for j,w in enumerate(inputs):
        state=np.zeros(len(sub),dtype=np.int32)
        state[0]=1
        for _ in range(q):
            for a in w:
                h=state.copy()
                for ids,b,c in act[a]:state[ids]+=h[b]*c
                state%=p
            norm[j]+=state
    norm%=p
    for l in range(q,-1,-1):
        for a in range(l+1):
            groups={}
            for i,s in enumerate(words):groups.setdefault((s[:a],s[2*q-l+a:]),[]).append((i,ix[s[a:2*q-l+a]]))
            for g in groups.values():
                i,h=zip(*g)
                rows=np.zeros((n,len(words)+1),dtype=np.int32)
                rows[:,i]=norm[:,h]
                if l==0:rows[:,-1]=[int(w.count('x')%p!=0 and w.count('y')%p!=0) for w in inputs]
                yield l,rows

def compute(p,a,b,n=24,detail=False):
    q=p-1
    words=['x'*(q-a)+w+'y'*(q-b) for w in balanced(a,b)]
    N=len(words)
    ker=np.eye(N+1,dtype=np.int32)
    old=N
    for l,R in randrows(p,words,n):
        T=(R@ker)%p
        for i in range(len(T)):
            if not T[i].any():continue
            j=int(np.flatnonzero(T[i])[0]);row=T[i]*pow(int(T[i,j]),-1,p)%p
            ker=np.delete((ker-ker[:,j,None]*row)%p,j,1)
            T=np.delete((T-T[:,j,None]*row)%p,j,1)
        if detail and old!=ker.shape[1]-1:
            print(l,ker.shape[1]-1,end='; ')
            old=ker.shape[1]-1
        if not ker[-1].any():
            print('FAIL',p,a,b,N,'at',l,'dim',ker.shape[1],flush=True)
            return
    j=int(np.flatnonzero(ker[-1])[0])
    v=(-ker[:,j]*pow(int(ker[-1,j]),-1,p))%p
    print('perhaps',p,a,b,N,ker.shape[1],sum(v[:-1]!=0),flush=True)
    if detail:print([(w,int(c)) for w,c in zip(words,v) if c])
    return v[:-1]
if __name__=='__main__':
    if len(sys.argv)>1:compute(*map(int,sys.argv[1:]),detail=True)
    else:
        for p in (5,7,11,13,17):
            for a in range(1,min(5,p)):
                compute(p,a,a,12)
