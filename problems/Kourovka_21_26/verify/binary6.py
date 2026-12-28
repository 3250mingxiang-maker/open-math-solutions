"""The binary six-space calculation of §113 in three coordinate planes.

A plane is a pair of bits stored in one integer. The multiplication table
uses permutations of the full 64 points. No data from GAP enter the search.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import permutations, product
from math import prod
from pathlib import Path
import json

V = tuple(product(range(4), repeat=3))
I = bytes(range(64))


def matrix(p, f):
    return bytes(16*f[0][v[p[0]]] + 4*f[1][v[p[1]]] + f[2][v[p[2]]] for v in V)


def mul(x, y):
    return bytes(x[i] for i in y)


def inv(x):
    z = bytearray(64)
    for i,j in enumerate(x):
        z[j] = i
    z = bytes(z)
    assert mul(z,x) == mul(x,z) == I
    return z


def subgroup(x, a):
    # Breadth-first closure from a subgroup x with one additional generator.
    done = set(x)
    todo = list(x)
    gen = tuple(x) + (a,)
    while todo:
        u = todo.pop()
        for b in gen:
            v = mul(u,b)
            if v not in done:
                todo.append(v)
                done.add(v)
    return frozenset(done)


def lattice(W):
    start = frozenset((I,))
    all_h, todo = {start}, [start]
    while todo:
        H = todo.pop()
        # Every proper subgroup lies in some normal predecessor chain
        # in a finite 3-group. Extend only by normalizing cosets of order 3.
        left = set(W-H)
        while left:
            g = min(left)
            coset = {mul(g,h) for h in H}
            left.difference_update(coset)
            if mul(g,mul(g,g)) not in H or coset != {mul(h,g) for h in H}:
                continue
            K = frozenset(H | coset | {mul(g,h) for h in coset})
            assert K <= W and len(K) == 3*len(H)
            if K not in all_h:
                assert K == subgroup(H,g)
                all_h.add(K)
                todo.append(K)
    return all_h


def orbit_type(H):
    sizes = []
    left = set(range(64))
    while left:
        v = min(left)
        orb = {g[v] for g in H}
        assert v in orb <= left
        sizes.append(len(orb))
        left.difference_update(orb)
    assert (max(sizes)==len(H)) == (len(H)<81)
    assert set(sizes) <= {1,3,9,27} and sum(sizes)==64
    return (len(H), *(sizes.count(s) for s in (1,3,9,27)))


def order(g):
    a = I
    for i in range(1,10):
        a = mul(a,g)
        if a==I:
            return i
    raise AssertionError("unexpected order in W")


def table(xs):
    return [[list(a),b] for a,b in sorted(Counter(xs).items())]


def main():
    plane = [(0,)+x for x in permutations((1,2,3))]
    for f in plane:
        assert all(f[a^b] == (f[a]^f[b]) for a,b in product(range(4),repeat=2))
    rotations = [f for f in plane if f==(0,1,2,3) or f[1]!=1 and f[f[1]]!=1]
    assert len(rotations)==3
    shifts = [(0,1,2),(1,2,0),(2,0,1)]
    W = frozenset(matrix(p,a) for p in shifts for a in product(rotations,repeat=3))
    assert len(W)==81 and all(mul(a,b) in W for a,b in product(W,repeat=2))
    nines = {g for g in W if order(g)==9}
    assert len(nines)==36
    for g in nines:
        h=mul(g,mul(g,g))
        assert all(h[i]!=i for i in range(1,64))
    Hs = lattice(W)
    assert len(Hs)>1 and W in Hs
    # The unique orbit of size nine is the union of punctured coordinate planes.
    # Pairs whose sum stays in it recover the individual planes.
    s = {g[1] for g in W}
    assert len(s)==9 and len({g[5] for g in W})==len({g[21] for g in W})==27
    assert all((a^b in s)==(a!=b and
              (a.bit_length()-1)//2==(b.bit_length()-1)//2) for a,b in product(s,repeat=2))
    N = set()
    for p in permutations(range(3)):
        for a in product(plane,repeat=3):
            g = matrix(p,a)
            t = inv(g)
            if all(mul(g,mul(x,t)) in W for x in W):
                N.add(g)
    assert len(N)==324 and W <= N
    # Independent description of the order-four subgroup.
    up = (0,1,2,3)
    bar = (0,1,3,2)
    L = {matrix(p,(b,b,b)) for p in ((0,1,2),(0,2,1)) for b in (up,bar)}
    assert len(L)==4 and L <= N and {mul(a,b) for a,b in product(L,repeat=2)}==L
    assert all(mul(a,b)==mul(b,a) for a,b in product(L,repeat=2))
    core = {h for h in L if all(mul(g,mul(h,inv(g))) in L for g in N)}
    assert core=={I}
    left = set(nines)
    classes = []
    while left:
        x=min(left)
        orb={mul(w,mul(x,inv(w))) for w in W}
        assert x in orb <= left
        left.difference_update(orb)
        # A commuting linear map is determined by the image of a cyclic
        # vector. Count invertible maps by checking the associated bases.
        def spans(v):
            got = {0}
            for _ in range(6):
                got |= {u^v for u in got}
                v=x[v]
            return len(got)==64
        assert spans(1)
        centers = sum(spans(v) for v in range(1,64))
        assert centers==63
        classes.append([len(orb),centers,sum(mul(x,n)==mul(n,x) for n in N)])
    assert all(mul(l,x)!=mul(x,l) for l in L-{I} for x in nines)
    data = {
        "Linear":[prod(64-2**i for i in range(6)),len(W),len(N),len(core)],
        "Orbits":table(orbit_type(H) for H in Hs),
        "Orders":table((order(x),sum(x[j]==j for j in range(1,64))) for x in W),
        "Nines":sorted(classes),
        "Free":[len(L),len(nines),len(nines)//len(L)]
    }
    Path("binary6.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("Binary six-space",len(Hs),"subgroups,",len(N),"normalizer elements,",
          len(nines),"elements of order nine.")


if __name__ == "__main__":
    main()
