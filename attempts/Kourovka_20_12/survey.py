if not __debug__:
    raise RuntimeError("assertions required")

from geometry import *
from verify_cycle import amenable
def leftgate(v, size):
    P=sorted({red(a+b) for a,b in product(*v.args[:2])})
    Q={red(inv(p)+q) for p in P for q in P}
    for u,w in combinations(sorted(Q),2):
        v.eq(u,w)
    words={w:i for w,i in v.rel.items() if w and max(map(abs,w))<=3}
    print(len(P),len(Q),len(words),Counter((w.count(3)+w.count(-3), len(w)) for w in words),flush=True)
    return words
if __name__=='__main__':
    for k in (72,85):
        size=(4,3,5)
        v=Anchored();v.setup(normalize(*size,*list(shapes(*size))[k]))
        leftgate(v,size)
