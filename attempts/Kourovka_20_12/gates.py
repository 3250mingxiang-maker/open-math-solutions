if not __debug__:
    raise RuntimeError("assertions required")

from geometry import *
from verify_cycle import amenable
from replay import pivot_image
from portable import eliminable
from functools import lru_cache
@lru_cache(None)
def easy(w):
    if not w:return False
    symbols=sorted(set(map(abs,w)))
    if len(symbols)==1:return True
    if len(symbols)>2:raise ValueError(w)
    tr=dict(zip(symbols,(1,2)))
    return bool(amenable(tuple(tr[abs(i)] if i>0 else -tr[-i] for i in w)))
def gate(v,k,full=False):
    A,B,C,_,_=v.args
    P=sorted({red(a+b) for a,b in product(A,B)})
    L=sorted({red(inv(p)+q) for p in P for q in P})
    R=sorted({red(c+inv(d)) for c in C for d in C})
    mat=[[v.eq(p,c) for c in R] for p in L]
    for i,j in combinations(range(len(L)),2):
        z=v.eq(L[i],L[j])
        for h,t in zip(mat[i],mat[j]):
            if h==t:v.add(-h,z)
            else:v.triangle(h,t,z)
    for i,j in combinations(range(len(R)),2):
        z=v.eq(R[i],R[j])
        for row in mat:
            v.triangle(row[i],row[j],z)
    if full:
        for seq in (L,R):
            for p,q,r in combinations(seq,3):
                v.triangle(v.eq(p,q),v.eq(p,r),v.eq(q,r))
    ws={w:i for w,i in v.rel.items() if not w or max(map(abs,w))<=3}
    if k==72:
        for w,i in ws.items():
            if 3 not in w and -3 not in w and easy(w):v.add(-i)
    print('diff',len(ws),len(v.cnf),flush=True)
    for p,i in ws.items():
        if not eliminable(p):continue
        eq={}
        for w,j in ws.items():
            if i==j:continue
            r=pivot_image(p,w)
            if r in eq:
                f=eq[r]
                v.add(-i,-j,f);v.add(-i,-f,j)
            else:
                eq[r]=j
                if easy(r):v.add(-i,-j)
def run(k,lim=1000,full=False):
    size=(4,3,5)
    v=Anchored()
    t=monotonic()
    v.setup(normalize(*size,*list(shapes(*size))[k]))
    A,B,C,aa,cc=v.args
    for X,Y,Z in both(A,B,C):total(v,X,Y,Z)
    gate(v,k,full)
    print('base',k,len(v.base),len(v.rel),len(v.cnf),monotonic()-t,flush=True)
    import word_oracle
    word_oracle.range=lambda *a:range(lim) if a==(100000,) else range(*a)
    try:n=word_oracle.fast_refine(v)
    except RuntimeError as e:print(e,v.slow,len(v.cnf),monotonic()-t);return
    print('UNSAT',n,v.slow,len(v.cnf),monotonic()-t)
    v.solver.delete()
    with Solver(name='glucose4',bootstrap_with=v.cnf) as s:
        if s.solve() is not False:raise RuntimeError('second')
    print('PASS',k,monotonic()-t)
if __name__=='__main__':
    import sys
    for k in (72,85):run(k,int(sys.argv[1]),bool(int(sys.argv[2])))
