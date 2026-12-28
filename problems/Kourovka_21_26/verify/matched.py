"""Matched almost simple and solvable extensions.

Enumerate permutations and the orbits of ordered tuples of Sylows. Count
all exact simultaneous prescriptions in a specified kernel. For pullbacks
use projection pairs for the actual intersections, including those which
do not project onto the separate intersections.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import json

import numpy as np


def factors(n):
    ans = {}
    d = 2
    while n > 1:
        if n % d == 0:
            ans[d] = 1
            while n % d == 0:
                n //= d
                ans[d] *= d
        d += 1
    return ans


def histogram(values):
    return [list(key) + [n] for key, n in sorted(Counter(values).items())]


def counts(values):
    return [list(item) for item in sorted(Counter(values).items())]


# Right action on the first m letters, zero based, identity elsewhere.
ONE = bytes(range(256))


def perm(xs):
    v = bytes(xs)
    assert sorted(v) == list(range(len(v)))
    return v + ONE[len(v):]


def cyc(*cycles):
    z = bytearray(ONE)
    for c in cycles:
        for x, y in zip(c, c[1:] + c[:1], strict=True):
            assert z[x] == x
            z[x] = y
    return perm(z)


def mul(x, y):
    return x.translate(y)


@lru_cache(None)
def inv(g):
    z = bytearray(256)
    for i, x in enumerate(g):
        z[x] = i
    assert mul(bytes(z), g) == ONE
    return bytes(z)


def conj(S, g):
    return frozenset(mul(mul(inv(g), x), g) for x in S)


def span(gens, limit):
    vals = {ONE}
    queue = [ONE]
    for x in queue:
        for y in gens:
            z = mul(x,y)
            if z not in vals:
                vals.add(z)
                queue.append(z)
                assert len(vals) <= limit
    return vals


def small_generators(elements):
    gens = []
    H = {ONE}
    for g in elements:
        if g not in H:
            gens.append(g)
            H = span(gens, len(elements))
    assert H == set(elements)
    return gens


class Group:
    def __init__(self, gens, r, rank, order):
        """Record a homomorphism to an elementary abelian group.

        Character images of the listed generators are specified by the
        index of a basis vector, or -1 for zero.
        """
        z = (0,) * rank
        tags = {ONE:z}
        self.el = [ONE]
        self.r = r
        self.gens = [g for g, _ in gens]
        for x in self.el:
            for y, i in gens:
                w = mul(x, y)
                v = tags[x]
                assert -1 <= i < rank
                t = v if i == -1 else v[:i] + ((v[i]+1) % r,) + v[i+1:]
                if w not in tags:
                    tags[w] = t
                    self.el.append(w)
                    assert len(self.el) <= order
                else:
                    assert tags[w] == t
        assert len(tags) == order and len(set(tags.values())) == r**rank
        self.order = order
        self.tags = tags
        self.parts = factors(order)
        self.data = {}

    def sylow(self, p):
        H = {ONE}
        gens = []
        extra = self.parts[p]
        # Every proper subgroup of a finite p-group has strictly larger
        # normalizer. Grow by p-elements in that normalizer.
        while len(H) < extra:
            for x in self.el:
                if x in H:
                    continue
                w, n = x, 1
                while w != ONE and n < extra:
                    t = w
                    for _ in range(p-1):
                        t = mul(t, w)
                    w = t
                    n *= p
                if w == ONE and conj(gens, x) <= H:
                    gens.append(x)
                    H = span(gens, extra)
                    break
            else:
                raise AssertionError("incomplete Sylow")
        assert len(H) == extra
        return frozenset(H)

    def table(self, p):
        if p not in self.data:
            P = self.sylow(p) if p in self.parts else frozenset([ONE])
            orbit = [P]
            pos = {P:0}
            for Q in orbit:
                for g in self.gens:
                    T = conj(Q, g)
                    if T not in pos:
                        pos[T] = len(orbit)
                        orbit.append(T)
            n = len(orbit)
            assert n % p == 1 and self.order % (n*len(P)) == 0
            meet = Counter(P & Q for Q in orbit)
            mins = [X for X in meet if not any(Y < X for Y in meet)]
            assert mins
            self.data[p] = orbit, pos, meet, mins
        return self.data[p]


def vector_space(group, form):
    r = group.r
    assert len(form) in (1, 2)

    def label(v):
        out = 0
        for row in reversed(form):
            assert len(row) == len(v)
            out = r*out + sum(a*b for a,b in zip(v,row,strict=True)) % r
        return out

    mapping = {g:label(v) for g, v in group.tags.items()}
    c = r**len(form)
    assert Counter(mapping.values()) == {i:group.order//c for i in range(c)}
    return group, c, mapping


def linear(group, *rows):
    return vector_space(group, [tuple(map(int, s)) for s in rows])


def masks(group, prefix, rank, dim):
    # Ordered independent binary forms. Different bases of a row space
    # matter when the quotient on the other side has distinguished axes.
    for zz in product(range(1, 2**rank), repeat=dim):
        if len(set(zz)) == dim:
            yield prefix + ''.join(map(str,zz)), vector_space(group,
                [[(x >> i) & 1 for i in range(rank)] for x in zz])


def fractional(q, outer):
    """PSL and its diagonal and field extensions on the projective line."""
    def add(x, y):
        if q == 7:
            return (x+y) % 7
        if q == 8:
            return x ^ y
        return (x%3+y%3)%3 + 3*((x//3+y//3)%3)

    def times(x, y):
        if q == 7:
            return (x*y) % 7
        if q == 8:
            # w^3 = w + 1
            a = 0
            while y:
                if y & 1:
                    a ^= x
                x = x << 1
                if x & 8:
                    x ^= 11
                y >>= 1
            return a
        # w^2 = -1
        a, b = x%3, x//3
        u, v = y%3, y//3
        return (a*u-b*v)%3 + 3*((a*v+b*u)%3)

    f = range(q)
    char = {7:7, 8:2, 9:3}[q]
    assert all(times(x,add(y,z)) == add(times(x,y),times(x,z)) and
               times(x,times(y,z)) == times(times(x,y),z) for x,y,z in product(f,repeat=3))

    def power(x, n):
        y = 1
        for _ in range(n):
            y = times(y,x)
        return y

    star = {power(x,2) for x in f}
    # All translations and negative reciprocal generate the projective
    # special group (upper and lower elementary matrices).
    a = {7:[1], 8:[1,2,4], 9:[1,3]}[q]
    gen = [(perm([add(x,t) for x in f]), -1) for t in a]
    gen.append((perm([q] + [times(char-1,power(x,q-2)) for x in range(1,q)] + [0]), -1))
    frob = perm([power(x,char) for x in f])
    if q != 8:
        ns = min(set(f) - star)
        diag = perm([times(x,ns) for x in f])
    if outer == "m":
        gen.append((mul(diag, frob), 0))
    else:
        if "d" in outer:
            gen.append((diag,0))
        if "f" in outer:
            gen.append((frob,int("d" in outer)))
    r = 3 if q == 8 else 2
    base = q * (q*q - 1) // (1 if q == 8 else 2)
    return Group(gen, r, len(outer), base*r**len(outer))


def outer_groups():
    g = Group([(cyc((0,1)),0), (cyc(tuple(range(5))),-1)], 2, 1, 120)
    yield "S5", linear(g,"1")
    for q,t in [(7,"d"), (9,"d"), (9,"f"), (9,"m"), (8,"f")]:
        yield f"L{q}{t}", linear(fractional(q,t),"1")
    g = fractional(9,"df")
    yield from masks(g, "L9df", 2, 1)
    yield "L9dfV", linear(g,"10","01")


def wreath4():
    # Affine ternary four-space with the full signed binary tree group.
    signs = cyc((0,1))
    bottom = cyc(*[(i,3+i) for i in range(3)])
    top = cyc(*[(i,6+i) for i in range(6)])
    return Group([(cyc((0,1,2)),-1),(signs,0),(bottom,1),(top,2)], 2, 3, 10368)


def wreath3(params):
    # A4 wr C3, followed by selected simultaneous outer and block flips.
    shift = cyc(*[(i,4+i,8+i) for i in range(4)])
    flip = cyc(*[(2+4*i,3+4*i) for i in range(3)])
    swap = cyc(*[(4+i,8+i) for i in range(4)])
    core = [(cyc((0,1),(2,3)),-1), (cyc((1,2,3)), -1), (shift,-1)]
    if params == 0:
        return Group([core[0],(core[1][0],0),(shift,1)],3,2,5184)
    if params == 4:
        return Group(core+[(flip,0),(swap,1)],2,2,20736)
    return Group(core+[([None,flip,swap,mul(flip,swap)][params],0)],2,1,10368)


def companions():
    g = wreath4()
    yield from masks(g, "W", 3, 1)
    yield from masks(g, "W", 3, 2)
    for j in [1,2,3]:
        yield f"B{j}", linear(wreath3(j),"1")
    g = wreath3(4)
    yield from masks(g, "D", 2, 1)
    yield from masks(g, "D", 2, 2)
    g = wreath3(0)
    for a,b in product(range(3),repeat=2):
        if (a,b) != (0,0):
            yield f"T{a}{b}", vector_space(g, [(a,b)])



def sylow_action(G, kernel):
    # Split the complete product of Sylow sets into kernel orbits.
    gens = small_generators(kernel)
    dims, transitions = [], []
    for p in G.parts:
        orbit, pos, _, _ = G.table(p)
        dims.append(len(orbit))
        transitions.append([[pos[conj(P,g)] for P in orbit] for g in gens])
    n = prod(dims)
    assert n <= 16200 and len(kernel) <= 10368
    words = list(product(*(range(d) for d in dims)))
    index = {word:j for j,word in enumerate(words)}
    orbits = []
    owner = [-1]*n
    for j in range(n):
        if owner[j] >= 0:
            continue
        queue = [j]
        label = len(orbits)
        owner[j] = label
        for i in queue:
            for k in range(len(gens)):
                dest = tuple(transitions[u][k][x] for u,x in enumerate(words[i]))
                y = index[dest]
                if owner[y] < 0:
                    owner[y] = label
                    queue.append(y)
                else:
                    assert owner[y] == label
        orbits.append((words[j],len(queue)))
        assert len(kernel) % len(queue) == 0
    assert len(words) == sum(m for _,m in orbits) and min(owner) == 0
    return orbits, np.array(owner,dtype=np.int64)


def factor_summary(name, data):
    G, c, tag = data
    kernel = [x for x in G.el if tag[x] == 0]
    assert len(kernel)*c == G.order
    orbits, owner = sylow_action(G, kernel)
    summary = []
    ways = 1
    for p in G.parts:
        orbit, _, meet, minima = G.table(p)
        groups = Counter((len(M),len({tag[x] for x in M}),meet[M]) for M in minima)
        core = len(frozenset.intersection(*orbit))
        summary.append([p,G.parts[p],len(orbit),core,len(meet),
                        [list(k)+[v] for k,v in sorted(groups.items())]])
        ways *= len(minima)
    # For fixed P, label each right Sylow by its exact minimum (if
    # attained) at P. It suffices to fix one P-tuple in each kernel
    # orbit. The target labels need only be consistent for this tuple.
    hist, exact = Counter(), Counter()
    sizes = [m for _,m in orbits]
    assert ways <= 24 and max(sizes) <= 16200
    for left, weight in orbits:
        labels = np.array([0],dtype=np.int64)
        for index,p in zip(left,G.parts,strict=True):
            orbit,_,_,mins = G.table(p)
            inter = [orbit[index] & Q for Q in orbit]
            different = set(inter)
            choices = [u for u in different if not any(v < u for v in different)]
            assert len(choices) == len(mins)
            key = {u:j for j,u in enumerate(choices)}
            digits = np.array([key.get(u,-1) for u in inter],dtype=np.int64)
            # -1 marks failure in at least one digit. These finite labels
            # and all array counts are bounded by 24*16200, well in range.
            labels = np.where((labels[:,None] < 0) | (digits < 0), -1,
                              labels[:,None]*len(choices)+digits).ravel()
        assert labels.size == owner.size
        take = labels >= 0
        totals = np.bincount(owner[take]*ways+labels[take],
                             minlength=len(sizes)*ways).reshape(len(sizes),ways)
        for m, row in zip(sizes,totals.tolist(),strict=True):
            k = len(kernel)//m
            assert sum(row) <= m
            hist[k*sum(row)] += weight*m
            for val in row:
                exact[k*val] += weight*m
    assert sum(hist.values()) == len(owner)**2 and sum(exact.values()) == len(owner)**2*ways
    assert min(hist) > 0 and min(exact) > 0, (name, min(hist), min(exact))
    return [name,G.order,c,summary,counts(sizes),counts_from(hist),counts_from(exact)]


def counts_from(counter):
    return [list(item) for item in sorted(counter.items())]


def match_summary(left, right, a, b):
    # For the prime of the quotient, compute the intersection itself as
    # a subdirect product on its two projections. Their common image can
    # be smaller than either of the two preliminary images.
    X, c, alpha = left
    Y, d, beta = right
    assert c == d and c in (2,3,4)
    p = 3 if c == 3 else 2
    n = X.order*Y.order//c
    assert c*n == X.order*Y.order
    A,_,ac,_ = X.table(p)
    B,_,bc,_ = Y.table(p)
    counter = Counter()
    for u, cu in ac.items():
        im = {alpha[x] for x in u}
        for v, cv in bc.items():
            common = im & {beta[y] for y in v}
            U = frozenset(x for x in u if alpha[x] in common)
            V = frozenset(y for y in v if beta[y] in common)
            assert {alpha[x] for x in U} == common == {beta[y] for y in V}
            counter[U,V] += cu*cv
    assert sum(counter.values()) == len(A)*len(B)
    # Componentwise strict containment on projection pairs, with
    # multiplicities counting distinct right Sylows.
    minima = [(u,v) for u,v in counter if not any(
        U <= u and V <= v and (U,V) != (u,v) for U,V in counter)]

    def size(u,v):
        # Applies also to the intersection of all pairs. In general
        # images need to be intersected again after taking intersections.
        Xim = {alpha[x] for x in u}
        Yim = {beta[y] for y in v}
        assert len(u)%len(Xim) == len(v)%len(Yim) == 0
        return (len(u)//len(Xim))*(len(v)//len(Yim))*len(Xim & Yim)

    core = size(frozenset.intersection(*(u for u,_ in counter)),
                frozenset.intersection(*(v for _,v in counter)))
    spectrum = histogram((size(u,v),len({alpha[x] for x in u}),counter[u,v])
                         for u,v in minima)
    P = X.parts[p]*Y.parts[p]//c
    assert P == factors(n)[p]
    smallest = min(size(u,v) for u,v in counter)
    assert core <= smallest and (core == smallest) == (len(minima) == 1)
    tuples = prod(s[2] for s in a[3]+b[3])
    exact_choices = len(minima)*prod(sum(z[3] for z in s[5]) for s in a[3]+b[3] if s[0]!=p)
    lower = a[6][0][0]*b[6][0][0]
    assert lower > 0 and c*lower <= n
    return [a[0],b[0],n,c,p,P,len(A)*len(B),core,len(counter),spectrum,
            tuples**2,tuples**2*exact_choices,lower]


def main():
    outer = dict(outer_groups())
    sides = dict(companions())
    factors = {}
    for name,data in sorted((outer | sides).items()):
        row = factor_summary(name,data)
        factors[name] = row
        if name in outer:
            print(name,"kernel orbits",row[4],"minima per coset",row[5][0][0],row[6][0][0])
        else:
            assert len(row[4]) == 1 and row[4][0][1] == 1
    rows = []
    for a,X in sorted(outer.items()):
        for b,Y in sorted(sides.items()):
            if X[1] == Y[1]:
                rows.append(match_summary(X,Y,factors[a],factors[b]))
    assert len(factors) == 79 and len(rows) == 160
    print("Factors",len(factors),"matched",len(rows),"by quotient",counts(t[3] for t in rows))
    print("Different minimal orders",sum(len({u[0] for u in t[9]}) > 1 for t in rows))
    print("Ordered pairs of Sylow families",sum(t[10] for t in rows))
    print("With exact targets",sum(t[11] for t in rows))
    Path("matched.json").write_text(json.dumps(
        {"factors":list(factors.values()), "matches":rows},separators=(",",":"))+"\n",
        encoding="utf-8")


if __name__ == "__main__":
    main()
