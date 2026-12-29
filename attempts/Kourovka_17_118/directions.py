"""Exact finite verification of the proposed relation at 7, rank 5.
No Burnside-group relation or rank of the unknown module is assumed computed.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
from itertools import product
from collections import Counter
from math import comb
import numpy as np

def exps(d,q,k):
    return [e for e in product(range(q+1),repeat=d) if sum(e)==k]

def monomial_table(points,E,p):
    powers=np.ones((p,len(points),points.shape[1]),dtype=np.uint16)
    for i in range(1,p):powers[i]=(powers[i-1]*points)%p
    out=np.ones((len(E),len(points)),dtype=np.uint16)
    for i in range(points.shape[1]):
        out=(out*powers[[e[i] for e in E],:,i])%p
    return out

def rowrank(A,p):
    R=A.astype(np.int32)
    n=0
    for j in range(R.shape[1]):
        k=np.flatnonzero(R[n:,j])
        if not k.size:continue
        R[[n,n+k[0]]]=R[[n+k[0],n]]
        R[n]=R[n]*pow(int(R[n,j]),-1,p)%p
        z=(-R[:,j:j+1])%p;z[n]=0
        R[:,j:]=(R[:,j:]+z*R[n,j:])%p
        n+=1
        if n==len(R):break
    return n

def check():
    p=7;q=p-1;d=5
    pts=np.array([(0,)*i+(1,)+v for i in range(d)
                  for v in product(range(p),repeat=d-i-1)],dtype=np.uint16)
    assert len(pts)==len(set(map(tuple,pts)))==(p**d-1)//q==2801
    assert len({tuple((pts[i]*a)%p) for i in range(len(pts)) for a in range(1,p)})==p**d-1
    E=[e for e in product(range(p),repeat=d) if sum(e)%q==1]
    lower=[e for e in E if sum(e)<=19]
    top=[e for e in E if sum(e)==25]
    dual=exps(d,q,5)
    print('projective points',len(pts),'function dimensions',sorted(Counter(map(sum,E)).items()),flush=True)
    assert len(E)==len(pts) and len(lower)==2675
    assert len(dual)==len(top)==comb(9,4)==126
    assert {tuple(q-j for j in e) for e in top}==set(dual)
    A=monomial_table(pts,lower,p)
    B=monomial_table(pts,dual,p)
    C=monomial_table(pts,top,p)
    # 2801*36 exceeds 65535. Split dot products into 3 sums and reduce.
    assert 1024*36+6<65536
    def dot(X,Y):
        Z=np.zeros((len(X),len(Y)),dtype=np.uint16)
        for i in range(0,len(pts),1024):
            Z=(Z+X[:,i:i+1024]@Y[:,i:i+1024].T)%p
        return Z
    assert not dot(A,B).any()
    M=dot(C,B)
    # Sum of a product of top and dual monomials is (-1)^(d+1)
    # on complementary pairs, and zero otherwise.
    exact=np.array([[int(all(i+j==q for i,j in zip(e,f))) for f in dual] for e in top],dtype=np.uint16)
    assert np.array_equal(M,exact)
    assert rowrank(M,p)==126
    print('checked lower/dual orthogonality',len(A)*len(B),'and full top/dual pairing',len(C)*len(B),'rank 126',flush=True)
    x,y=pts[:,:2].T
    c=np.array([(-2 if t==0 else 1) if a==1 and t in (0,1,6) else 0 for a,t in zip(x,y)],dtype=np.int32)%p
    f=(-2*(x.astype(np.int32)**5+x.astype(np.int32)**3*y.astype(np.int32)**2+x.astype(np.int32)*y.astype(np.int32)**4))%p
    assert np.array_equal(c,f)
    assert np.count_nonzero(c)==3*p**(d-2)==1029
    assert not ((A.astype(np.int32)@c)%p).any()
    moments=C.astype(np.int32)@c%p
    nz=[(e,int(v)) for e,v in zip(top,moments) if v]
    assert nz==[((1,6,6,6,6),5),((3,4,6,6,6),5),((5,2,6,6,6),5)]
    print('three slices',Counter(map(int,c)),'nonzero top moments',nz,flush=True)
    print('bounds in projective dimensions 1..4',[(p+1-5)*p**i for i in range(d-1)])
    print('PASS polynomial checks only. Membership in the cover is untested.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    check()
