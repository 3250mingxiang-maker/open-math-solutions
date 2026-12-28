"""Exact bounds and small list checks for odd nilpotent normal subgroups.

No iteration through finite linear groups in unbounded degree. All tails
are proved by the monotonicities in solution.md §25.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from itertools import product
import json
from math import isqrt
from pathlib import Path


def two(n):
    return n & -n


def small_sp(e):
    if e == 9:
        # A Sylow of Sp4(3) is Q8 wr C2. Three involutions preserve
        # the planes, and the swap coset has eight.
        return 2*two(24)**2, 3+8
    assert e in (3,5,7,11)
    return two(e*(e*e-1)), 1


def estimates(e, q, odd_field, even_field):
    # 'odd_field' relaxes the loss for X to include field automorphisms.
    # q need not be a field size if only used as a lower bound.
    u,i = small_sp(e)
    odd = F(q,6) + F(3*(e*e-1),2)*q**(e//3)
    if odd_field:
        odd += e**2 * q**((e+3)//3)
    h = F(q*u,3)
    inv = i*(q**(2*e//3)+q**(e//2))
    other = 0
    if even_field:
        a = isqrt(q)
        assert a*a==q
        other = u*(a+1)*a**e
        h *= a
    bad = 1+odd+inv+other
    costs = [(bad+2*h)/q**e]
    if not even_field:
        costs.append((2*bad+h+F(e*e*q,2))/q**e)
    assert all(0<c<1 for c in costs), (e,q,costs)
    return list(map(str,costs))


def lists():
    # The only special binary palette action needed in the proof.
    # GL2(3) contains x |-> a x, x |-> x^3 on F9, where i^2=-1.
    def mul(x,y):
        a,b = x
        c,d = y
        return ((a*c-b*d)%3,(a*d+b*c)%3)
    pts = list(product(range(3),repeat=2))[1:]
    group = {tuple(pts.index(mul(a,(c,d*t%3))) for c,d in pts)
             for a in pts for t in (1,-1)}
    one = tuple(range(8))
    assert len(group)==16 and one in group
    def compose(x,y):
        return tuple(x[k] for k in y)
    assert {compose(x,y) for x in group for y in group} == group
    moved = sorted(sum(j!=i for i,j in enumerate(g)) for g in group
                   if g!=one and compose(g,g)==one)
    assert moved == [6,6,6,6,8]
    assert sum(F(1,2**(d//2)) for d in moved)==F(9,16)
    assert (2*3)**3 < 2**9 and (2*5)**2 < 2**10
    # q=7, X3 the full scalar group of order three, H={+1,-1}.
    data = []
    for t in range(7):
        cells = {}
        for v in range(1,7):
            if (v+t)%7:
                cells.setdefault(pow(v+t,3,7),set()).add(pow(v,2,7))
        assert len(cells)==2 and min(map(len,cells.values()))>=2
        assert len(set().union(*cells.values()))==3
        data.append(sorted(map(len,cells.values())))
    return dict(binary_moved=moved, seven=data)


def main():
    rows = []
    for e in (3,5,7,9,11):
        for x,y,q in [(False,False,7), (True,False,324),
                      (False,True,25), (True,True,324)]:
            rows.append([e,q,x,y,estimates(e,q,x,y)])
    # Uniform tail k>=5 and the one-dimensional semilinear bounds.
    factor = 4+F(4,7)+F(9,49)
    tail = factor * F(15**3,7**5)
    assert tail < 1 and 6**3 < 7*5**3
    assert F(1,9)+F(1,2)+2*(F(1,7)+F(1,49)+F(1,343)) < 1
    assert F(2,5)+F(3,7)+F(1,49)+F(1,343) < 1 and F(4,25)>F(1,7)
    # Multiplicity of an odd-dimensional module when q == 3 mod 4.
    for d,h in [(3,16),(5,2**9)]:
        assert 7**d-7-(2*h+4)*8 > 0
    data = dict(small=rows, tail=str(tail), lists=lists())
    Path("nilpotent_bounds.json").write_text(
        json.dumps(data,indent=2)+"\n", encoding="utf-8")
    worst = max((F(s),e,q,x,y) for e,q,x,y,c in rows for s in c)
    print("odd nilpotent normal subgroups:",len(rows),"rows, largest cost",worst)
    print("uniform tail",tail,"binary lists and all seven translations verified")


if __name__ == "__main__":
    main()
