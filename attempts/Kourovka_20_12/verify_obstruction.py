"""Exact, standard-library checks for a local obstruction to a proof by grouping.

This is NOT a counterexample to Kourovka 20.12. The last checks explicitly
show that the ambient group fails the binary unique product property.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product


def mul(a, b):
    """The even-sum lattice with multiplication v*w = v + D(v) w."""
    x, y, z = a
    u, v, w = b
    return (x - u if y & 1 else x + u,
            y - v if z & 1 else y + v,
            z - w if x & 1 else z + w)


def inv(a):
    x, y, z = a
    return (x if y & 1 else -x, y if z & 1 else -y, z if x & 1 else -z)


E = (0, 0, 0)
# These integer triples are the entire input to the finite checks.
S = ((0, 0, 2), (0, 0, -2), (1, 0, 1), (-1, 0, 1),
     (-1, 2, 1), (1, 2, 1), (-1, 0, -1), (1, 0, 3),
     (1, 1, 0), (3, 1, 0), (1, -1, 0), (1, -1, 2),
     (1, 1, 2), (3, -1, 2))
INDICES = ((3, 7, 11, 13), (0, 1, 2, 6, 7, 8, 9, 12), (0, 1, 2, 6, 7))
A, B, C = (tuple(S[j] for j in idx) for idx in INDICES)


def counts(L, R):
    return Counter(mul(a, b) for a in L for b in R)


def singles(table):
    return {x for x, k in table.items() if k == 1}


def box(r):
    return tuple(t for t in product(range(-r, r + 1), repeat=3)
                 if sum(t) % 2 == 0)


def peel(cols, outputs, exception=None):
    """Greatest subset of columns with no singleton except possibly exception.

    Each column is a set of products, so deleting it decrements each
    incident count once. A column with a private product outside the
    exception can belong to no feasible subset of the current columns.
    """
    active = set(range(len(cols)))
    owners = {g: set(js) for g, js in outputs.items() if g != exception}
    q = deque(next(iter(js)) for js in owners.values() if len(js) == 1)
    while q:
        j = q.popleft()
        if j not in active:
            continue
        active.remove(j)
        for g in cols[j]:
            if g == exception:
                continue
            js = owners[g]
            js.remove(j)
            if len(js) == 1:
                q.append(next(iter(js)))
    return sorted(active)


def incidence(L, R, reverse=False):
    cols, outputs = [], defaultdict(set)
    for j, y in enumerate(R):
        col = {mul(y, x) if reverse else mul(x, y) for x in L}
        assert len(col) == len(L)
        cols.append(col)
        for g in col:
            outputs[g].add(j)
    return cols, outputs


def hereditary_two(L, R):
    """Test ALL nonempty subrectangles with at least two cells.

    Single-row or single-column cases follow from cancellation. For the
    other cases enumerate subsets of the shorter side and all possible
    exceptional product labels. Zero exceptional labels is covered too.
    """
    reverse = len(L) > len(R)
    short, long = (R, L) if reverse else (L, R)
    calls = 0
    for size in range(2, len(short) + 1):
        for rows in combinations(short, size):
            cols, outputs = incidence(rows, long, reverse)
            for g in outputs:
                calls += 1
                core = peel(cols, outputs, exception=g)
                assert not core, (rows, g, core)
    total = (2**len(L) - 1) * (2**len(R) - 1) - len(L) * len(R)
    return total, calls


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(S) == len(set(S)) == 14
    assert all(sum(x) % 2 == 0 and mul(inv(x), x) == mul(x, inv(x)) == E for x in S)
    assert tuple(map(len, (A, B, C))) == (4, 8, 5)
    P, Q = tuple(counts(A, B)), tuple(counts(B, C))
    paths = Counter(mul(mul(a, b), c) for a, b, c in product(A, B, C))
    assert paths == Counter(mul(a, mul(b, c)) for a, b, c in product(A, B, C))
    assert (len(P), len(Q), len(paths), sum(paths.values())) == (21, 29, 51, 160)
    histogram = dict(sorted(Counter(paths.values()).items()))
    assert histogram == {2: 15, 3: 22, 4: 8, 5: 4, 6: 2}
    print("Full triple multiplicities", histogram)
    for label, L, R, expected in (("A,B", A, B, 11), ("B,C", B, C, 18),
                                  ("AB,C", P, C, 10), ("A,BC", A, Q, 6)):
        assert len(singles(counts(L, R))) == expected
        total, calls = hereditary_two(L, R)
        print(f"{label}  singletons={expected}  subrectangles={total}  peelings={calls}")
    assert singles(counts(A, Q)).isdisjoint(singles(counts(P, C)))
    # A separate, direct failure of binary UP.
    assert not singles(counts(S, S))
    print("S,S  singletons=0")
    # Recover a binary failure from the product set itself.
    Dinv = tuple(map(inv, paths))
    U = box(3)
    T = tuple(U[j] for j in peel(*incidence(Dinv, U)))
    assert len(T) == 32 and not singles(counts(Dinv, T))
    print("D^-1,T  sizes=51,32  singletons=0")
    # Test the quantitative inequality and the finite extraction at a larger scale.
    V = box(13)
    u = len(counts(map(inv, A), V))
    v = len(counts(map(inv, P), V))
    assert (len(V), u, v) == (9841, 12364, 16601)
    assert u + v < 3 * len(V)
    print(f"Prefix sum at radius 13: {u} + {v} = {u+v} < {3*len(V)}")
    print("PASS. Local obstruction verified. The ambient group fails binary UP.")


if __name__ == "__main__":
    main()
