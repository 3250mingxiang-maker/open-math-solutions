"""The second group of §59, using supports and W stabilizer bit sets."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
from pathlib import Path
import json


def compute():
    perms = []
    for a,b,c,d in product(range(3),repeat=4):
        shift = (a,b,c)
        perms.append(tuple(3*((i+d)%3) + (j+shift[i])%3
                           for i in range(3) for j in range(3)))
    assert len(set(perms))==81
    power = list(range(512))
    W = []
    for x in power:
        W.append(sum(1<<k for k,g in enumerate(perms)
                     if sum(1<<g[i] for i in range(9) if x>>i&1)==x))
    B = [u+8*v+64*w for u,v,w in product([0,3,5,6],repeat=3)]
    # Replace nonzero F4 coordinates by 1 using the scalar base of P.
    # The stabilizer is now the base on the zero positions extended by
    # precisely these common W stabilizers, including for empty support.
    hist = Counter()
    pairs = Counter()
    size = 3**13
    for z in power:
        for b in B:
            h = W[b]&W[z]
            order = 3**z.bit_count()*h.bit_count()
            assert size%order==0
            hist[order]+=3**(9-z.bit_count())
            pairs[z,h]+=1
    assert sum(hist.values())==2**24
    assert all(a*n%size==0 for a,n in hist.items())
    doubles = sorted([a,a*n//size] for a,n in hist.items())
    mins = []
    for z,h in sorted(pairs,key=lambda t:3**t[0].bit_count()*t[1].bit_count()):
        if not any((v&z)==v and (k&h)==k for v,k in mins):
            mins.append((z,h))
    support = Counter()
    for z,h in mins:
        assert 3**z.bit_count()*h.bit_count()==3
        if z:
            assert h==1
            support[3]+=1
        else:
            # On the 27 positions of the next signed representation,
            # the other minima arise by conjugating lifts by the base.
            g = perms[((h-1) & -(h-1)).bit_length()-1]
            r = sum(i!=j for i,j in enumerate(g))
            assert r%3==0
            support[3*r] += 3**(2*(r//3))
    assert support=={3:9,9:27,27:6561}
    return dict(order=2**24*size,cosets=sum(hist.values()),
                normalized=len(pairs),minima_normalized=len(mins),
                supports=sorted([a,b] for a,b in support.items()),
                double_cosets=doubles)


if __name__=="__main__":
    answer=compute()
    Path("tower.json").write_text(json.dumps(answer,indent=2)+"\n",encoding="utf-8")
    print("Alternating layers at 3",answer)
