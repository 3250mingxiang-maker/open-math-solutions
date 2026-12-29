"""Formal signed exponent lists for the multi-split criterion in Section 17.
Integers throughout. The two FLINT ranks are over Q. No points are sampled.
"""
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'localmath'))
from flint import fmpz_mat,ctx
ctx.threads=1

@lru_cache(maxsize=8192)
def alt(shifts):
    """Sort sums of shifts with a permutation of 0,...,k-1, retaining signs."""
    if not shifts:
        return {():1}
    k=len(shifts)
    out=defaultdict(int)
    for i,j in enumerate(shifts):
        a=j+k-1
        for other,x in alt(shifts[:i]+shifts[i+1:]).items():
            if a in other:
                continue
            seq=tuple(sorted(other+(a,)))
            out[seq]+=(-1 if (seq.index(a)-i)%2 else 1)*x
    return {key:v for key,v in out.items() if v}

def row(U,V):
    """One tag. U first permanent column has sign -, V last has sign +."""
    s,t=len(U),len(V)
    q=defaultdict(int)
    for first,J in [(True,U),(False,V)]:
        for i,j in enumerate(J):
            w=J[:i]+J[i+1:]
            left=alt(tuple(h+1 for h in w)) if first else alt(U)
            right=alt(V) if first else alt(w)
            power=j+(0 if first else t-1)
            sign=i+(1 if first else s)
            # Pair disjoint lists. By degree, the unmarked maximum is bounded.
            h=sum(U)+sum(V)+s*(s-1)//2+t*(t-1)//2-power-(s+t-2)*(s+t-3)//2
            if h<s+t-2:continue
            valid=[(b,y,set(b)) for b,y in right.items() if not b or b[-1]<=h]
            for a,x in left.items():
                if a and a[-1]>h:continue
                for b,y,bset in valid:
                    if bset.isdisjoint(a):
                        parity=sign+sum(r>l for r in a for l in b)
                        q[power,tuple(sorted(a+b))]+=(-1 if parity%2 else 1)*x*y
    return {key:v for key,v in q.items() if v}

def shifts(k,s,cap=None):
    """Strictly increasing nonnegative lists with excess k over the minimum."""
    if not s:
        if k==0:yield ()
        return
    if cap is None:cap=k
    for j in range((k+s-1)//s,min(cap,k)+1):
        for pref in shifts(k-j,s-1,j):
            yield pref+(s-1+j,)

def test(n,D):
    rows=[]
    T=(n-1)*(n-2)//2+D-1
    goal=(D-1,tuple(range(n-1)))
    for s in range(n-D+1,D):
        t=n-s
        k=T-s*(s-1)-t*(t-1)
        for j in range(k+1):
            for U in shifts(j,s):
                for V in shifts(k-j,t):
                    q=row(U,V)
                    assert all(a+sum(L)==T and len(L)==n-1 for a,L in q)
                    rows.append(q)
    keys=sorted({a for q in rows for a in q}|{goal})
    matrix=[[q.get(a,0) for a in keys] for q in rows]
    r=fmpz_mat(matrix).rank()
    e=[int(a==goal) for a in keys]
    aug=fmpz_mat(matrix+[e]).rank()
    print('n',n,'D',D,'shape',len(rows),len(keys),'ranks',r,aug,
          'isolated',r==aug,flush=True)
    return r==aug

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    total=0
    exceptions=[]
    for n in range(6,int(sys.argv[1])+1):
        for D in range((n+1)//2+2,n):
            if not test(n,D):exceptions.append((n,D))
            total+=1
        alt.cache_clear()
    print('DONE cases',total,'target absent from span',exceptions)
