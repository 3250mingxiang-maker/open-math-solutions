"""Sparse, exact necessary-condition tests for the rank-four p=7 construction.
No conclusion about unrestricted degree 19 follows from inconsistency here.
Uses Python 3 and NumPy, one CPU thread. No GPU required.
"""
import os
for key in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[key]='1'
from itertools import combinations, permutations
from math import factorial
import numpy as np
import sys

P=7
Q=6
def candidates(a,b,separate):
    """Top words beginning with a x's and ending with b z's.
    If separate is true, also require all x's to precede all z's.
    """
    m=18-a-b
    for y in combinations(range(m),6):
        non_y=[i for i in range(m) if i not in y]
        choices = [non_y[:6-a]] if separate else combinations(non_y,6-a)
        for x in choices:
            s=['z']*m
            for i in y: s[i]='y'
            for i in x: s[i]='x'
            yield 'x'*a+''.join(s)+'z'*b

def norm_table(words,inputs):
    """All substring coefficients via the exponential recursion in verify_top.py."""
    substr=sorted({w[i:j] for w in words for i in range(19) for j in range(i,19)})
    pos={w:i for i,w in enumerate(substr)}
    actions={a:[] for a in 'xyz'}
    for a in 'xyz':
        for k in range(1,Q+1):
            dest=[i for i,w in enumerate(substr) if w.endswith(a*k)]
            src=[pos[substr[i][:-k]] for i in dest]
            actions[a].append((np.asarray(dest,dtype=np.int32), np.asarray(src,dtype=np.int32),
                               pow(factorial(k),-1,P)))
    N=np.zeros((len(substr),len(inputs)),dtype=np.int16)
    for j,w in enumerate(inputs):
        state=np.zeros(len(substr),dtype=np.int16)
        state[0]=1
        for r in range(Q):
            for a in w:
                old=state.copy()
                for dest,src,c in actions[a]:
                    state[dest]+=c*old[src]
                state%=P
            N[:,j]+=state
    N%=P
    # N has zero constant coefficient after adding the identity term.
    N[0]=0
    assert not any(N[i].any() for i,w in enumerate(substr) if len(w)<Q)
    return pos,N

def equations(words,inputs):
    pos,N=norm_table(words,inputs)
    for length in range(Q,19):
        for i in range(19-length):
            j=i+length
            groups={}
            for col,w in enumerate(words):
                groups.setdefault((w[:i],w[j:]),[]).append((col,pos[w[i:j]]))
            for context,terms in groups.items():
                for k,x in enumerate(inputs):
                    rhs=int(length==18 and all(x.count(a)%P for a in 'xyz'))
                    row={col:int(N[h,k]) for col,h in terms if N[h,k]}
                    if row or rhs:
                        yield length,i,context,x,row,rhs

def solve(a,b,separate,inputs,verbose=False):
    words=sorted(candidates(a,b,separate))
    assert len(words)==len(set(words))
    assert all(len(w)==18 and all(w.count(c)==6 for c in 'xyz') for w in words)
    print(f'prefix={a} suffix={b} separated={separate} columns={len(words)} '
          f'inputs={len(inputs)}',flush=True)
    piv={}
    steps=0
    old=6
    for length,i,context,x,row,rhs in equations(words,inputs):
        if length!=old and verbose:
            print(f'  through length {old}: rank {len(piv)}',flush=True)
        old=length
        steps+=1
        while row:
            ph=min(row)
            z=row.pop(ph)
            if ph not in piv:
                t=pow(z,-1,P)
                piv[ph]=({u:t*v%P for u,v in row.items()},t*rhs%P)
                if length<18 and len(piv)==len(words):
                    # All previous equations are homogeneous, so only zero remains.
                    assert inputs[0]=='xyz'
                    print(f'  INCONSISTENT: homogeneous rows already have full rank '
                          f'{len(piv)} at window {length}, equation {steps}',flush=True)
                    return False
                break
            other,f=piv[ph]
            rhs=(rhs-z*f)%P
            for u,v in other.items():
                e=(row.get(u,0)-z*v)%P
                if e:
                    row[u]=e
                else:
                    row.pop(u,None)
        else:
            if rhs:
                print(f'  INCONSISTENT at equation {steps}, rank {len(piv)}, '
                      f'window={length}, input={x}',flush=True)
                return False
    sol={}
    for ph in sorted(piv,reverse=True):
        row,f=piv[ph]
        t=(f-sum(v*sol.get(u,0) for u,v in row.items()))%P
        if t: sol[ph]=t
    print(f'  SUBSYSTEM ONLY consistent: {steps} rows, rank {len(piv)}, '
          f'support {len(sol)}',flush=True)
    return True

def input_words(n):
    return ([''.join(w) for w in permutations('xyz')]+[
        'xzyxz','zyxyx','xyzzxy','xyzyx','xzxyyz','zyyxzyx','zxyzyx','zxxyz',
        'yxzyyzx','yzxyxzz','xxyzyzx','xxzyyxz','yzzxxzy','xyxzyxz','zzxyxyz',
        'xyzxzyxyz','zxyxyyzx','zxxyxzzyx','xyxzyzxxy','zzyxzyyx','zyzxxzyy',
        'yxyzxyzzyx','zxzyxzxzzzy','xzyxyzxxzyz','yxzxzyxyz','yyzzxxzzxyxy'
    ])[:n]

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions.')
    if len(sys.argv)>1:
        a,b,s,n=map(int,sys.argv[1:])
        solve(a,b,bool(s),input_words(n),True)
    else:
        for a,b,s in [(4,4,False),(3,3,True),(2,2,True)]:
            solve(a,b,s,input_words(6))
