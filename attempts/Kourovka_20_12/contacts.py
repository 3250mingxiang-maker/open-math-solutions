"""Column contacts for the three residual (4,3,5) normal forms. See Section 17.

A variable is true precisely when its relator vanishes. The integer letters
1, 2, 3, -4, -5 stand for x, y, u, v, w. There is no bound on the group.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from avoid_search import normalize, reduced, shapes
from geometry import both, mark, total
from portable import learn
from small_triples import Search, inverse
from verify_cycle import amenable

CASES = (72, 85)  # unconditional index bound
GRID_CASES = (71, *CASES)
REPS = ((), (-4,), (-5,))


def normal_form(case):
    assert case in GRID_CASES
    return normalize(4, 3, 5, *list(shapes(4, 3, 5))[case])


def base(case):
    """Basic necessary conditions, with no further restriction on activity."""
    v = Search()
    A, B, C, left, right = v.args = normal_form(case)
    for factor in (A, B, C):
        for a, b in combinations(factor, 2):
            v.add(-v.eq(a, b))
    counts = Counter(reduced(a + b + c) for a, b, c in product(A, B, C))
    assert sum(counts.values()) == 60 and len(counts) == 42
    for x in counts:
        if counts[x] == 1:
            v.add(*sorted({v.eq(x, y) for y in counts if y != x}))
    for x, y, z in combinations(sorted(counts), 3):
        v.triangle(v.eq(x, y), v.eq(x, z), v.eq(y, z))
    for (X, Y, Z), anchors in zip(both(A, B, C), (left, right), strict=True):
        for a, b, i, j in anchors:
            assert reduced(X[a] + Y[b]) == reduced(X[i] + Y[j])
            choices = []
            for c in Z:
                t = X[a] + Y[b] + c
                forbidden = {v.eq(t, x + y + z) for x, y, z in product(X, Y, Z) if z != c}
                choices.append(mark(v, [-f for f in sorted(forbidden)]))
            v.add(*choices)
        # At least two distinct grouped singleton outputs avoiding each row.
        total(v, X, Y, Z)
    v.base = list(v.rel.items())
    learn(v)
    return v


def edge_words(args):
    """For each j < k compute all possible m with v_j = m v_k.

    First remove the terminal v_j from all outputs in column j. The
    remaining words lie in the three-generator alphabet of H.
    """
    A, B, C = args[:3]
    columns = []
    for j, tail in enumerate(REPS):
        column = {
            reduced(a + b + c + inverse(tail)) for a, b, c in product(A, B, C[2 * j : 2 * j + 2])
        }
        assert all(abs(i) <= 3 for w in column for i in w)
        columns.append(column)
    return {
        (j, k): sorted({reduced(inverse(s) + t) for s, t in product(columns[j], columns[k])})
        for j, k in combinations(range(3), 2)
    }


def add_contacts(v, keep=None):
    """Any two of (m v_k = v_j), (n v_k = v_j), (m = n) imply the third."""
    for (j, k), words in edge_words(v.args).items():
        if keep is not None:
            words = [m for m in words if keep(j, k, m)]
        labels = [v.eq(m + REPS[k], REPS[j]) for m in words]
        for r, s in combinations(range(len(words)), 2):
            v.triangle(labels[r], labels[s], v.eq(words[r], words[s]))


@lru_cache(maxsize=200000)
def obstruction(w):
    """A sufficient test on a canonical relator in a generating PAIR."""
    if not w or len(w) > 12:
        return False
    alphabet = sorted(set(map(abs, w)))
    assert len(alphabet) <= 2
    if len(alphabet) == 1:
        return True
    rename = dict(zip(alphabet, (1, 2), strict=True))
    return bool(amenable(tuple(rename[i] if i > 0 else -rename[-i] for i in w)))


def in_H(v):
    return [(w, i) for w, i in v.rel.items() if all(abs(a) <= 3 for a in w)]


def forbid_middle(v):
    # J is nonamenable in 72 and 85 by Sections 14 and 16.
    # For 71 use this formula only in the u in J branch of Section 17.6.
    for w, i in in_H(v):
        if 3 not in w and -3 not in w and obstruction(w):
            v.add(-i)


def prepared(case):
    v = base(case)
    add_contacts(v)
    forbid_middle(v)
    return v
