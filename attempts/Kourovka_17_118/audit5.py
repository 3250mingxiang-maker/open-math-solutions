"""Standalone replay for the p=5 upper bound in solution.md.

Uses only Python, NumPy and lie5_hints.json.gz. No solver code or saved
reduction matrices. The file specifies choices of valid rows, not coefficients.
An optional --integer uses uint16 instead of exact binary64 dot products.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS',
             'VECLIB_MAXIMUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[name]='1'
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from time import perf_counter
import gzip, json, sys
import numpy as np

if not __debug__: raise SystemExit('Assertions required.')
dot_type=np.uint16 if '--integer' in sys.argv else np.float64
F=np.uint8
letters='abcd'
ops=[(i,j,k) for i in letters for j in letters for k in letters if j<k]
def sort(s):
    return ''.join(sorted(s))
def remove(s,x):
    assert x in s
    return s.replace(x,'',1)
def zeros(r,c):
    return np.zeros((r,c),dtype=F)
def dot(x,y):
    # Both arrays have residues in [0,4]. Every product, subtotal and
    # final sum is an exactly representable integer below 2^16.
    assert x.shape[1]==y.shape[0] and x.shape[1]<=4095
    assert x.dtype==y.dtype==F
    if x.size==0 or y.size==0:
        return zeros(x.shape[0],y.shape[1])
    if dot_type==np.uint16:
        v=np.einsum('ij,jk->ik',x.astype(dot_type),y.astype(dot_type),
                    dtype=np.uint16,optimize=False)
    else:
        v=x.astype(dot_type) @ y.astype(dot_type)
    return (v.astype(np.uint16)%5).astype(F)

def solve(A,B):
    """Solve A X=B. Refuse singular blocks, using the pivot order in the hints."""
    n=len(A)
    assert A.shape==(n,n) and B.shape[0]==n
    if n<=24:
        M=np.hstack([A,B])
        for j in range(n):
            z=int(M[j,j])
            assert z!=0
            M[j]=(pow(z,-1,5)*M[j])%5
            v=(5-M[:,j:j+1])%5
            v[j]=0
            M=(M+v*M[j])%5
        assert np.array_equal(M[:,:n],np.eye(n,dtype=F))
        return M[:,n:]
    k=n//2
    # Eliminate the top-left block by a Schur complement.
    left=solve(A[:k,:k],np.hstack([A[:k,k:],B[:k]]))
    rest=(np.hstack([A[k:,k:],B[k:]])+5-dot(A[k:,:k],left))%5
    low=solve(rest[:,:n-k],rest[:,n-k:])
    high=(left[:,n-k:]+5-dot(left[:,:n-k],low))%5
    return np.vstack([high,low])

# Keys are sorted strings. T[s] evaluates raw columns in the retained list.
# I[s] is the list of retained positions. L[s,x] appends x to a shorter list.
T={x:np.ones((1,1),dtype=F) for x in letters}
I={x:[0] for x in letters}
L={}
def form_blocks(s):
    m=0
    for x in letters:
        size=len(I[remove(s,x)]) if x in s else 0
        L[s,x]=slice(m,m+size)
        m+=size
    assert m<=4095
    return m

def partition_row(s,u,m):
    """Enumerate the four nonempty ordered blocks by choosing subsets
    of remaining positions. Merge equal letters only after counting choices."""
    remain=remove(s,u)
    assert len(s) in (5,9,13)
    start={remain:np.ones((1,1),dtype=F)}
    for later in (3,2,1,0):
        nxt={}
        for rem,vec in start.items():
            choices=Counter()
            for length in range(1 if later else len(rem),len(rem)-later+1):
                for part in combinations(rem,length):
                    choices[''.join(part)]+=1
            head=s
            for x in rem: head=remove(head,x)
            cache={'':(head,vec)}
            def append(block):
                if block in cache: return cache[block]
                prefix,v=append(block[:-1])
                x=block[-1]
                w=sort(prefix+x)
                if w==s:
                    z=zeros(1,m)
                    z[:,L[w,x]]=v
                else:
                    z=dot(v,T[w][L[w,x]])
                cache[block]=(w,z)
                return w,z
            for block,count in choices.items():
                r=rem
                for x in block: r=remove(r,x)
                value=append(block)[1]
                nxt[r]=(nxt.get(r,0)+(count%5)*value)%5
        start=nxt
    assert list(start)==['']
    return start['']

def derivatives(s,m,previous):
    """Compute each raw derivative by its last output letter, then stack."""
    for op,(i,y,z) in enumerate(ops,5):
        if y not in s or z not in s: continue
        b=sort(remove(remove(s,y),z)+i)
        if len(b)==1:
            a=zeros(1,m)
            a[0,L[s,z]]=1
        else:
            table=[]
            for last in letters:
                if last not in b: continue
                shorter=remove(b,last)
                v=zeros(len(I[shorter]),m)
                if last==i:
                    # Jacobi for the last argument [y,z].
                    for t,h,sign in ((y,z,1),(z,y,4)):
                        mid=sort(shorter+t)
                        v[:,L[s,h]]=(sign*T[mid][L[mid,t]])%5
                if i in shorter:
                    r=L[s,last]
                    v[:,r]=(v[:,r]+previous[shorter,op])%5
                table.append(v)
            a=np.vstack(table)
        assert len(a)==len(T[b])
        yield op,b,a

def run():
    start=perf_counter()
    hints={}
    with gzip.open(Path(__file__).with_name('lie5_hints.json.gz'),'rt',encoding='ascii') as f:
        for w,rows in json.load(f):
            assert len(w)==4 and all(type(n) is int and n>=0 for n in w)
            s=''.join(x*n for x,n in zip(letters,w))
            assert s not in hints
            hints[s]=rows
    used=Counter()
    prev={}
    terminal=False
    checked=False
    for n in range(2,22):
        future={}
        raw=left=0
        for key in combinations_with_replacement(letters,n):
            s=''.join(key)
            m=form_blocks(s)
            rows=hints.pop(s,[])
            piv=[row[0] for row in rows]
            assert all(type(c) is int and 0<=c<m for c in piv)
            assert sorted(set(piv))==piv
            mat=zeros(len(piv),m)
            pending=defaultdict(list)
            for j,(col,op,source) in enumerate(rows):
                assert type(op) is int and type(source) is int
                if op==0:
                    assert n==2 and source==0
                    mat[j,:]=1
                    used['alternating']+=1
                elif 1<=op<=4:
                    assert n in (5,9) and source==0 and letters[op-1] in s
                    mat[j,:]=partition_row(s,letters[op-1],m)
                    used['K'+str(n)]+=1
                else:
                    assert 5<=op<5+len(ops)
                    pending[op].append((j,source))
                    used['derivative']+=1
            cache={}
            for op,b,D in derivatives(s,m,prev):
                E=D[I[b]]
                cache[b,op]=E
                if op in pending:
                    loc,which=map(list,zip(*pending.pop(op)))
                    assert all(0<=k<len(T[b]) for k in which)
                    mat[loc]=(D[which]+5-dot(T[b][which],E))%5
            assert not pending
            keep=sorted(set(range(m)).difference(piv))
            R=zeros(m,len(keep))
            R[keep]=np.eye(len(keep),dtype=F)
            R[piv]=solve(mat[:,piv],(5-mat[:,keep])%5)
            assert not dot(mat,R).any()
            assert all(s.count(x)<=6 for x in letters) or len(keep)==0
            if s=='aaaabbbcccddd':
                target=partition_row(s,'a',m)
                print('K13 direct subsets:',m,'columns,',np.count_nonzero(target),'raw nonzeros,',
                      len(keep),'retained',flush=True)
                assert target.any() and not dot(target,R).any()
                checked=True
            I[s],T[s]=keep,R
            for k,M in cache.items(): future[k]=dot(M,R)
            raw+=m
            left+=len(keep)
        print(f'n={n} raw={raw} retained={left} elapsed={perf_counter()-start:.2f}',flush=True)
        prev=future
        if left==0:
            terminal=True
            break
    assert terminal and checked and not hints
    print('PASS. Pivot counts',dict(used),'total',sum(used.values()),'dot dtype',dot_type.__name__)

if __name__=='__main__':
    run()
