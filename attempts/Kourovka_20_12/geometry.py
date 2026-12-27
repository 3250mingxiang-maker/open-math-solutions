"""Round 3 collision geometry for grouped products."""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from time import monotonic
import os
os.environ['KOUROVKA_NATIVE']='1'
import avoid_search as old
from avoid_search import reduced as red, normalize, shapes, inverse as inv, Anchored
from small_triples import canonical, Solver
from pysat.card import CardEnc, EncType
def mark(v, lits):
    f=v.pool.id()
    for l in lits:v.add(-f,l)
    v.add(f,*(-l for l in lits))
    return f
def active(v,A,B,C):
    P=sorted({red(a+b) for a,b in product(A,B)})
    d={(p,c):red(p+c) for p,c in product(P,C)}
    flags={}
    for p,c in d:
        forb={v.eq(d[p,c],w) for (t,u),w in d.items() if c!=u}
        flags[p,c]=mark(v,[-i for i in sorted(forb)])
    return P, d, flags
def both(A,B,C):
    return ((A,B,C),(list(map(inv,C)),list(map(inv,B)),list(map(inv,A))))
def at_least(v,lits,n):
    if n>len(lits):v.add();return
    for clause in CardEnc.atleast(lits,bound=n,vpool=v.pool, encoding=EncType.seqcounter).clauses:
        v.add(*clause)
def total(v,A,B,C):
    P,d,flags=active(v,A,B,C)
    # Unique grouped outputs using the first occurrence of each p.
    starts=[]
    for i,p in enumerate(P):
        start=mark(v,[-v.eq(p,t) for t in P[:i]])
        starts.append([mark(v,[start,flags[p,c]]) for c in C])
    n=len(A)
    at_least(v,[h for row in starts for h in row],(2*n+n-3)//(n-2))
    for a in A:
        opts=[]
        for p,sts in zip(P,starts):
            out=mark(v,[-v.eq(p,a+b) for b in B])
            for f in sts:opts.append(mark(v,[f,out]))
        at_least(v,opts,2)
    return P,d,flags

def check(k, size=(4,3,5),limit=0000):
    a,b=list(shapes(*size))[k]
    A,B,C,aa,cc=data=normalize(*size,a,b)
    v=Anchored()
    t=monotonic()
    v.setup(data)
    if not v.solver.solve():return
    for j,(X,Y,Z) in enumerate(both(A,B,C)):
        P,d,marks=total(v,X,Y,Z)
        if j==0 and size==(4,3,5) and k in (72,85):
            # Additional active left edges must meet a selected pair
            # with a different slope. See the separate argument.
            for p in P:
                if p not in ((),(3,)):
                    for c in Z:v.add(-marks[p,c])
        if not v.solver.solve():print('initial UNSAT');return
        print('side',j,'feasible',[(p,[c for c in Z if v.solver.solve(assumptions=[marks[p,c]])])for p in P if any(v.solver.solve(assumptions=[marks[p,c]]) for c in Z)],'elapsed',monotonic()-t)
    print('base',len(v.base),len(v.rel),len(v.cnf))
    if limit:
        import word_oracle
        word_oracle.range=lambda *a:range(limit) if a==(100000,) else range(*a)
        try:n=old.fast_refine(v)
        except RuntimeError as e:print(e,v.slow,len(v.cnf),monotonic()-t);return
        print('UNSAT',n,v.slow,len(v.cnf),monotonic()-t)
    v.solver.delete()
if __name__=='__main__':
    import sys
    for k in (72,85):check(k,limit=int(sys.argv[1]) if len(sys.argv)>1 else 0)
