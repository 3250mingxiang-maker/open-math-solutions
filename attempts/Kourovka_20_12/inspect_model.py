if not __debug__:
    raise RuntimeError("assertions required")

from geometry import *
import word_oracle
from replay import pivot_image
from portable import eliminable
from verify_cycle import amenable
from functools import lru_cache
def sample(k,limit):
    size=(4,3,5)
    A,B,C,aa,cc=data=normalize(*size,*list(shapes(*size))[k])
    v=Anchored();v.setup(data)
    for j,(X,Y,Z) in enumerate(both(A,B,C)):
        P,d,marks=total(v,X,Y,Z)
    t=monotonic()
    word_oracle.range=lambda *a:range(limit) if a==(100000,) else range(*a)
    try:n=word_oracle.fast_refine(v)
    except RuntimeError as e:print(e,v.slow,len(v.cnf),monotonic()-t)
    if v.solver.solve():
        pos=set(v.solver.get_model());ps=[w for w,i in v.base if i in pos and w]
        print('True',len(ps),sorted(ps,key=len))
        kn={w:frozenset((i,)) for i,w in enumerate(ps)}
        for j in range(4):
            p=min((w for w in kn if eliminable(w)),key=len,default=None)
            if p is None:break
            print('using',p,kn[p])
            nxt={}
            for w,inds in kn.items():
                r=pivot_image(p,w)
                if r:
                    e=inds|kn[p] if w!=r else inds
                    if not r in nxt or len(e)<len(nxt[r]):nxt[r]=e
            kn=nxt
            print('got',sorted(kn,key=len))
        print('Remaining',kn)
    v.solver.delete()
if __name__=='__main__':
    sample(72,800)
