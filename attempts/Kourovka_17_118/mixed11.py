"""Full degree-20 two-letter audit at p=11. One NumPy thread.
The certificate is assembled from the two small rational tables. The audit
then uses only the 184756 word entries and stable sorts with empty colors.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
from itertools import combinations,product
from math import comb,factorial
from time import perf_counter
import hashlib
import numpy as np
from test_uniform import block,special

def pack(w):return sum((a=='y')<<j for j,a in enumerate(w))
def unpack(z):return ''.join('xy'[z>>j&1] for j in range(20))
def tab(m):
    r=np.zeros(1<<(2*m),dtype=np.uint8)
    for w,c in block(m,11).items():r[pack(w)]=c
    return r

def run():
    start=perf_counter()
    W=np.array([z for z in range(1<<20) if z.bit_count()==10],dtype=np.uint32)
    N=len(W)
    assert N==184756
    rank=np.full(1<<20,-1,dtype=np.int32)
    rank[W]=np.arange(N,dtype=np.int32)
    perm={}
    for t in range(20):
        for r in range(1,20-t):
            # Position t goes to t+r, shifting the intervening slots left.
            mask=((2<<r)-1)<<t
            v=(W^ (W&mask)) | ((W>>1)&(((1<<r)-1)<<t)) | ((W&(1<<t))<<r)
            idx=rank[v]
            assert np.min(idx)>=0 and np.array_equal(W[idx],v)
            perm[t,r]=idx
    def merge(A):
        # A[j] acts on the first j old-color slots. Add a new final
        # color. The list returned is indexed by total prefix length.
        X=list(A);R=[A[0]]
        for t in range(20):
            for r in range(20-t):
                moved=X[r][perm[t,r]] if r else X[r]
                X[r]=(X[r+1]+moved)%11
            R.append(X[0])
        return R
    D4=tab(4);D6=tab(6)
    entry=(D4[W&255]*D6[W>>8])%11
    A=[np.zeros(N,dtype=np.uint8)]*21
    A[8]=entry
    mask=merge(A)[20]
    # Scalar controls for a few full shuffles.
    for num in (0,617,13461,112358):
        s=unpack(int(W[num]));c=0
        ol=[i for i in range(20) if s[i]=='x'];zr=[i for i in range(20) if s[i]=='y']
        for left in combinations(ol,4):
            for right in combinations(zr,4):
                sel=set(left+right)
                i=pack(s[j] for j in range(20) if j in sel)
                l=pack(s[j] for j in range(20) if j not in sel)
                c+=int(D4[i])*int(D6[l])
        assert c%11==mask[num]
    # Distinguished consecutive pair in the selected long subsequence.
    # On a balanced word both leftover colors can be assigned in r!s! ways.
    omega=np.zeros(N,dtype=np.int32)
    yy=np.zeros(N,dtype=np.int32)
    for j in reversed(range(1,20)):
        M=19-j
        values=[]
        for b in range(M+1):
            a=M-b
            values.append(sum((-1)**r*comb(a,r)*comb(b,9-r)*factorial(r)*factorial(9-r)
                       for r in range(10))%11)
        # Sum over the first letter i < j of det(w_i,w_j).
        yj=((W>>j)&1).astype(np.int32)
        z=(j+1)*yj+yy-10
        omega+=np.array(values,dtype=np.int32)[yy]*z
        yy+=yj
    for n in range(0,N,393):
        assert special(unpack(int(W[n])))%11==omega[n]%11
    L=((omega-mask.astype(np.int32)*pow(factorial(10),-1,11))%11).astype(np.uint8)
    print('p=11 balanced words',N,'support',np.count_nonzero(L),'sha256',hashlib.sha256(L.tobytes()).hexdigest(),flush=True)
    A=[L]*21
    T=np.stack(A)
    for h in range(2,11):
        A=merge(A)
        T+=np.stack(A)
    T%=11
    for j in range(1,21):
        assert np.all(T[j]==int(j==20)),(j,np.bincount(T[j]))
    print('PASS all',N*20,'labelled-prefix equations, residues 0 on 1..19 and 1 on 20')
    print('seconds',round(perf_counter()-start,3))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    run()
