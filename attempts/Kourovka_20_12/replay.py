if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from small_triples import inverse, canonical

@lru_cache(maxsize=300000)
def pivot_image(p,w):
    for j,c in enumerate(p):
        if p.count(c)+p.count(-c)==1:
            if c not in w and -c not in w:return w
            op=p[j+1:]+p[:j]
            rule={c:inverse(op),-c:op}
            return canonical(tuple(y for x in w for y in rule.get(x,(x,))))
    raise ValueError("Elimination requires a letter occurring once")

def check_batch(premises,w):
    """Recompute a C++ implication using Python word operations only."""
    while premises:
        p,*rest=premises
        if not rest and w==p:return
        w=pivot_image(p,w)
        premises=[pivot_image(p,q) for q in rest]
    if w:raise ValueError("Native implication failed replay")
