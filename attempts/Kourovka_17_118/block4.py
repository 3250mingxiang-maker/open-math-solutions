"""Two-letter invariant blocks. Exact exploratory calculations over small fields."""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[name]='1'
from functools import cache
from itertools import product, combinations
from math import comb, factorial
from time import perf_counter
import sys
import numpy as np

@cache
def diagrams(n):
    if not n:return ('',)
    return tuple('('+a+')'+b for j in range(n) for a in diagrams(j) for b in diagrams(n-1-j))
def support(w):
    stack=[]
    arcs=[]
    for j,c in enumerate(w):
        if c=='(':stack.append(j)
        else:arcs.append((stack.pop(),j))
    for bit in product(range(2),repeat=len(arcs)):
        a=list(w)
        for (i,j),k in zip(arcs,bit):
            a[i]='xy'[k];a[j]='yx'[k]
        yield ''.join(a),(-1)**sum(bit)

@cache
def Lpoly(gaps):
    # Coeff in L^m for prescribed y-runs. L=sum f_i (ad y)^i x.
    if len(gaps)==2:
        a,b=gaps
        return {(a+b,):(-1)**b*comb(a+b,b)}
    a,b=gaps[:2]
    out={}
    for u in range(b+1):
        c=(-1)**u*comb(a+u,u)
        for m,v in Lpoly((b-u,)+gaps[2:]).items():
            t=tuple(sorted((a+u,)+m))
            out[t]=out.get(t,0)+c*v
    return {m:c for m,c in out.items() if c}
def Mentry(w,i,j):
    a=list(map(len,w.split('x')))
    a[0]-=i;a[-1]+=j
    if min(a)<0:return {}
    return Lpoly(tuple(a))

@cache
def cutrun(r,p):
    # ordered nonempty pieces of exp(x)-1
    z=[0]*(r+1)
    for i in range(r+1):
        z[i]=sum((-1)**(i-k)*comb(i,k)*pow(k,r,p) for k in range(i+1))*pow(factorial(r),-1,p)%p
    return tuple(z)
@cache
def tpoly(runs,merges,p):
    out=[1]
    for r in runs:
        t=cutrun(r,p)
        out=[sum(t[i]*out[k-i] for i in range(max(0,k-len(out)+1),min(k,r)+1))%p for k in range(len(out)+r)]
    for _ in range(merges):
        assert out[0]==0
        out=[(a+b)%p for a,b in zip(out,out[1:]+[0])]
    return tuple(out)
def Tw(w,p):
    import itertools
    return tpoly(tuple(sorted(len(list(g)) for _,g in itertools.groupby(w))),w.count('xy'),p)

def assemble(m,p,first=True):
    ds=[s+'()' for s in diagrams(m-1)] if first else ['()'+s+'()' for s in diagrams(m-2)]
    states=[(i,j) for i in ([0] if first else (-1,0,1)) for j in (-1,0,1)]
    T=np.zeros((2*m+1,len(ds)),dtype=np.int64)
    A={}
    for col,d in enumerate(ds):
        for w,sgn in support(d):
            for i,j in states:
                for mon,c in Mentry(w,i,j).items():
                    k=(i,j,mon)
                    if k not in A:A[k]=np.zeros(len(ds),dtype=np.int64)
                    A[k][col]+=sgn*c
            for a,c in enumerate(Tw(w,p)):T[a,col]+=sgn*c
    return ds,sorted(A),np.stack([A[k] for k in sorted(A)])%p,T%p

def red(A,p):
    R=A.copy()%p
    n=0;J=[]
    for j in range(R.shape[1]):
        s=np.flatnonzero(R[n:,j])
        if not len(s):continue
        R[[n,n+s[0]]]=R[[n+s[0],n]]
        R[n]=R[n]*pow(int(R[n,j]),-1,p)%p
        v=(-R[:,j:j+1])%p;v[n]=0
        R=(R+v*R[n])%p
        n+=1;J.append(j)
    return J,R[:n]

def examine(m,p,first=True):
    start=perf_counter()
    ds,K,A,T=assemble(m,p,first)
    J,R=red(A,p)
    U=(T-T[:,J]@R)%p
    print('m',m,'p',p,'shape',A.shape,'rank',len(J),'T rank',len(red(T,p)[0]),'T mod A rank',len(red(U,p)[0]),'seconds',round(perf_counter()-start,2),flush=True)
    if U.any():
        for col in np.flatnonzero(U.any(axis=0))[:2]:
            print('kernel',[(ds[j],int(-c%p)) for j,c in zip(J,R[:,col]) if c]+[(ds[col],1)],U[:,col].tolist())
    if m<=p-1 and (p-1-m)%2==0:
        h=(p-1-m)//2
        tgt=sum(comb(h,j)*U[p-1-h-j] for j in range(h+1) if p-1-h-j<len(U))%p
        print('target',np.count_nonzero(tgt),flush=True)
        if tgt.any():
            col=int(np.flatnonzero(tgt)[0])
            print('sol',[(ds[j],int(-c%p)) for j,c in zip(J,R[:,col]) if c]+[(ds[col],1)],U[:,col].tolist(),flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:examine(*map(int,sys.argv[1:]))
    else:
        for m in range(3,10):examine(m,23)

