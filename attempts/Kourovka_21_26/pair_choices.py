"""Independent coordinates for the two-plane lists and §37 estimates."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


def field5():
    # Order 3 with polynomial X^2+X+1. Every order-3 group on this
    # plane is conjugate to this one. Compute its literal orbits.
    points=list(product(range(5),repeat=2))
    def rot(u):
        x,y=u
        return (-y%5,(x-y)%5)
    def color(u):
        assert rot(rot(rot(u)))==u
        return min(u,rot(u),rot(rot(u)))
    def scaled(v,a,t):
        return tuple((a*x+y)%5 for x,y in zip(v,t,strict=True))
    assert len({color(u) for u in points})==9
    rows=Counter()
    for u in points[1:]:
        for t in points:
            row=tuple(color(scaled(u,pow(2,j,5),t)) for j in range(4))
            ok=sum((0,0) not in (row[k],row[k+2]) and row[k]!=row[k+2] for k in range(2))
            assert ok
            # The unselected side permits at least one value of each parity.
            assert all(any(row[j]!=(0,0) for j in (k,k+2)) for k in range(2))
            rows[ok]+=1
    assert sum(rows.values())==600
    return sorted(rows.items())


def ratio_lattice(n):
    """Check the simultaneous swap test on up to three pairs over F5."""
    d=4**n
    V=list(product(range(4),repeat=n))
    index={v:i for i,v in enumerate(V)}
    add=[[index[tuple((x+y)%4 for x,y in zip(u,v,strict=True))]
          for u in V] for v in V]
    squares=frozenset(add[i][i] for i in range(d))
    boxes={frozenset(add[i][k] for k in squares) for i in range(d)}
    assert len(boxes)==len(squares)==2**n
    todo=[frozenset({0})]
    seen=set(todo)
    for H in todo:
        # Order-two steps generate the entire subgroup lattice.
        new={H|frozenset(add[i][a] for i in H) for a in range(d)
             if a not in H and add[a][a] in H}
        todo.extend(new-seen)
        seen.update(new)
    hist=Counter()
    for H in seen:
        assert all(add[a][b] in H for a,b in product(H,repeat=2))
        doubles={add[a][a] for a in H}
        # A whole box of ratios must work. Its intersection with the
        # possible swap coset must be covered by attainable squares.
        cosets={frozenset(add[a][b] for a in H) for b in range(d)}
        assert len(cosets)*len(H)==d
        for coset in cosets:
            good=sum((box&coset)<=doubles for box in boxes)
            assert good
            if len(H)!=d:
                assert any(not box&coset for box in boxes)
            hist[good]+=1
    return dict(pairs=n,subgroups=len(seen),tests=sum(hist.values()),boxes=sorted(hist.items()))


def bounds():
    planes=[]
    for r in [7,11,13]:
        A=r-1
        s=A&-A
        raw=F(r**2-1-(4 if r==7 else 6)*A-(2*r-1))
        lower=raw-(0 if r==7 else F(A,6))
        cap=max(4*s,A*A//4)
        assert lower>cap
        planes.append([r,str(lower),cap])
    tail=F(13,125)+F(4,25)+F(12,625)
    field=F(2+125,24**2)
    product_margin=F(27,64)*F(6**2,7)**3-6-F(1,49)
    assert tail<1 and field<F(3,8) and product_margin>0
    # The p-tree with two initial labels. Exhaust small joins by the
    # number of child types of the given selected branches, using only
    # the count of the colors (a necessary invariant of any orbit).
    joins=[]
    for p in [3,5,7]:
        for assigned in range(3):
            trials=[]
            for leaves in product([(0,),(1,)],repeat=assigned):
                available=[*leaves,*([(0,1)]*(p-assigned))]
                sums={sum(w) for w in product(*available)}-{0,p}
                assert len(sums)>=(1 if assigned==2 else 2)
                trials.append(len(sums))
            joins.append([p,assigned,min(trials)])
    return dict(planes=planes,semilinear=str(tail),field=str(field),
                product_margin=str(product_margin),joins=joins)


def main():
    data=dict(opposites=field5(),ratios=[ratio_lattice(n) for n in range(1,4)],bounds=bounds())
    print("Plane lists and compatible cosets",data)
    Path("pair_choices.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
