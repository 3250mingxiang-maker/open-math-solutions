if not __debug__:
    raise RuntimeError("assertions required")

from geometry import *
from verify_cycle import amenable
from functools import lru_cache
def ratios(v,P,C,full,allow=True):
    # right ratio c d^-1 = p^-1 q. Include all pair comparisons
    left={red(inv(p)+q) for p,q in permutations(P,2)}
    right={red(c+inv(d)) for c,d in permutations(C,2)}
    left.add(());right.add(())
    def table(L,R):
        for p,q in combinations(sorted(L),2):
            k=v.eq(p,q)
            for s in sorted(R):
                i,j=v.eq(p,s),v.eq(q,s)
                if i!=j:v.triangle(i,j,k)
                else:v.add(-i,k)
    table(left,right);table(right,left)
    if full:
        for L in (left,right):
            for a,b,c in combinations(sorted(L),3):
                v.triangle(v.eq(a,b),v.eq(b,c),v.eq(a,c))
    return len(left),len(right)

def prep(k,size=(4,3,5),full=True):
    a,b=list(shapes(*size))[k]
    A,B,C,aa,cc=data=normalize(*size,a,b)
    v=Anchored()
    v.setup(data)
    if not v.solver.solve():return v
    for j,(X,Y,Z) in enumerate(both(A,B,C)):
        P,d,marks=total(v,X,Y,Z)
        if not v.solver.solve():return v
        ratios(v,P,Z,full)
        if not v.solver.solve():return v
    if size==(4,3,5) and k==72:
        for w,i in list(v.rel.items()):
            if w and max(map(abs,w))<=2 and amenable(w):v.add(-i)
    return v

if __name__=='__main__':
    import sys
    import word_oracle
    lim=int(sys.argv[1])
    word_oracle.range=lambda *a:range(lim) if a==(100000,) else range(*a)
    for k in (72,85):
        t=monotonic()
        v=prep(k,full=bool(int(sys.argv[2])))
        print('base',k,len(v.base),len(v.rel),len(v.cnf),monotonic()-t,flush=True)
        try:n=word_oracle.fast_refine(v)
        except RuntimeError as e:print(e,v.slow,len(v.cnf),monotonic()-t);continue
        print('UNSAT',n,v.slow,len(v.cnf),monotonic()-t)
        v.solver.delete()
