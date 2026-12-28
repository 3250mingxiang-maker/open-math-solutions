"""Independent check of the parallel-prefix obstruction.

No project modules or generated inputs. Reconstruct contacts as conjugacy
classes of differences of *individual* output words. Enumerate compatible
subsets separately for each kind of contact, then join on the covered
outputs and reject any incompatible cross-family relations.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product


def neg(a):
    return tuple(-i for i in reversed(a))


def contract(a):
    # Cancel any adjacent inverse pair until none remain.
    i = 1
    while i < len(a):
        if a[i] + a[i - 1]:
            i += 1
        else:
            a = a[: i - 1] + a[i + 1 :]
            i = max(1, i - 1)
    while a and a[0] == -a[-1]:
        a = a[1:-1]
    return a


@cache
def circle(a):
    return frozenset(t[i:] + t[:i] for t in (a, neg(a)) for i in range(len(a)))


def primitive(a):
    b = contract(a)
    assert b
    n = next(j for j in range(1, len(b) + 1) if b[j:] + b[:j] == b)
    return min(circle(b[:n]))


def excluded_words():
    results = set()
    for x, y in [((1,), (2,)), ((2,), (1,)), ((-1, 2), (2,))]:
        for t in (y, neg(y)):
            for k in range(1, 17):
                for n in range(16):
                    a = x * k
                    for raw in [
                        a + t * n,
                        a + t + x * (n + 1) + neg(t),
                        a + t + neg(x) * (n + 1) + neg(t),
                        a + t + neg(x) * n + t,
                        x * (k + n) + t + x * n + t,
                    ]:
                        w = contract(raw)
                        assert w
                        for e in range(1, min(20, 24 // len(w)) + 1):
                            results.update(circle(w * e))
    return frozenset(results)


FORBIDDEN = excluded_words()


@cache
def clash(a, b):
    # The family of excluded words is closed under cyclic moves and
    # inversion. Try one orientation of a, and both orientations of b.
    for i in range(len(a)):
        for u in circle(b):
            if contract(a[i:] + a[:i] + u) in FORBIDDEN:
                return True
    return False


def compatible(S, T):
    return all(a == b or not clash(min(a, b), max(a, b)) for a, b in product(S, T))


def classify(r):
    specials = tuple(sorted(abs(j) for j in r if abs(j) > 2))
    if not specials:
        return (), r
    suffix = {(4,): (-4,), (3,): (-3,), (3, 4): (3, -4)}[specials]
    (h,) = [b[: -len(suffix)] for b in circle(r) if b[-len(suffix) :] == suffix]
    assert all(abs(j) <= 2 for j in h)
    return neg(suffix), h


def products(n):
    # Reduce linearly first. Cyclic moves are used on equations only.
    def linear(a):
        i = next((i for i in range(1, len(a)) if a[i - 1] + a[i] == 0), None)
        return a if i is None else linear(a[: i - 1] + a[i + 1 :])

    col = [(), (-2,), (3,), (-2, 3), (4,)][:n]
    row = [(), (-1,), (2, -1), (2, -1, -1)]
    mid = [(), (1,), (2,)]
    mult = Counter(linear(r + s + t) for r, s, t in product(row, mid, col))
    distinct = {primitive(i + neg(j)) for i, j in combinations(col, 2)}
    hits = defaultdict(lambda: defaultdict(set))
    for p, z in mult.items():
        if z != 1:
            continue
        for q in mult:
            if p == q:
                continue
            r = primitive(neg(p) + q)
            if r in FORBIDDEN or r in distinct:
                continue
            target, h = classify(r)
            hits[target][h].add(p)
    single = {p for p, z in mult.items() if z == 1}
    assert set.union(*(s for vals in hits.values() for s in vals.values())) == single
    return single, hits


def families(data):
    """Enumerate all subsets without a forbidden pair or pair of relations."""
    keys = sorted(data)
    pairs = {frozenset((p, q)): primitive(neg(p) + q) for p, q in combinations(keys, 2)}

    def both(p, q):
        return pairs[frozenset((p, q))]

    def visit(Q, candidates, R, H):
        yield len(Q), R, H
        for i, p in enumerate(candidates):
            fresh = frozenset(both(p, q) for q in Q)
            if not compatible(fresh, R) or not compatible(fresh, fresh):
                continue
            avail = [q for q in candidates[i + 1 :] if both(p, q) not in FORBIDDEN]
            yield from visit(Q + [p], avail, R | fresh, H | data[p])

    return list(visit([], keys, frozenset(), frozenset()))


def direct(n):
    D, F = products(n)
    assert len(D) == {4: 14, 5: 20}[n]
    assert len(F[()]) == 2 and len(F[(3,)]) == 92
    if n == 5:
        assert len(F[(4,)]) == len(F[(4, -3)]) == 64
    print(
        n,
        "columns, singles",
        len(D),
        "contact counts",
        sorted((key, len(d)) for key, d in F.items()),
        flush=True,
    )
    pair = families(F[(3,)])
    assert Counter(u for u, r, h in pair) == {0: 1, 1: 92, 2: 1946, 3: 5144, 4: 286}
    point = families(F[(4,)])
    if n == 5:
        assert Counter(u for u, r, h in point) == {0: 1, 1: 64, 2: 726, 3: 547, 4: 2}
        assert set(F[(4,)]) == set(F[(4, -3)])

    # The second copy differs just by the terminal marker 3.
    def shifted(p):
        assert not p or p[-1] != 3
        return p if p and p[-1] == 4 else p + (3,)

    for h, left in F[(4,)].items():
        assert {shifted(p) for p in left} == F[(4, -3)][h]
    print("within one family, compatible subsets", len(pair), len(point), flush=True)
    e, f = sorted(F[()])
    assert not compatible({e}, {f})
    for internal in [frozenset(), frozenset([e]), frozenset([f])]:
        needs = D - set().union(*(F[()][t] for t in internal))
        loose = strict = 0
        point_used = [(R, H) for _, R, H in point if compatible(internal, R)]

        @cache
        def options(cells):
            return [(R, H) for R, H in point_used if cells <= H]

        for _, R, H in pair:
            if not compatible(internal, R):
                continue
            missing = needs - H
            first = frozenset(p for p in missing if not p or abs(p[-1]) < 3)
            second = frozenset(p[:-1] for p in missing if p and p[-1] == 3)
            last = frozenset(p for p in missing if p and p[-1] == 4)
            assert len(missing) == len(first) + len(second) + len(last)
            for (S, K), (T, L) in product(options(first), options(second)):
                if not last <= K | L:
                    continue
                loose += 1
                if compatible(R, S) and compatible(R, T) and compatible(S, T):
                    strict += 1
        print("internal", sorted(internal), "covers", loose, "joint survivors", strict, flush=True)
        assert loose == (134 if n == 5 and not internal else 0)
        assert strict == 0


if __name__ == "__main__":
    direct(4)
    direct(5)
    print("PASS both parallel-prefix cases independently")
