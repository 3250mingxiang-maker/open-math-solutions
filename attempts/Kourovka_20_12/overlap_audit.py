"""Independent integer-word audit of the two overlap bounds.

Rebuild products by listing the original triples. Work directly with
partial matchings of the six resulting labels. This file reads no data
and imports no code from the project.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations, permutations, product


def inverse(t):
    return tuple(-i for i in reversed(t))


def concatenate(*items):
    w = sum(items, ())
    for i in range(1, len(w)):
        if w[i - 1] == -w[i]:
            return concatenate(w[: i - 1], w[i + 1 :])
    return w


def normalized(w):
    # Cyclic conjugacy up to inversion.
    while w and w[0] == -w[-1]:
        w = w[1:-1]
    return min((p[i:] + p[:i] for p in (w, inverse(w)) for i in range(len(p))), default=())


def short_obstructions():
    result = set()

    def include(v):
        q = normalized(v)
        assert q
        for power in range(1, 1 + 16 // len(q)):
            result.add(q * power)

    include((2,))
    for m in range(1, 17):
        include((1,) * m)
        for y in [(-2,), (2,)]:
            for n in range(17):
                include((1,) * m + y * n)
                if n:
                    for j in [-1, 1]:
                        include((1,) * m + y + (j,) * n + inverse(y))
                include((1,) * m + y + (-1,) * n + y)
                include((1,) * (m + n) + y + (1,) * n + y)
    return result


FORBIDDEN = short_obstructions()


def block(z):
    last = [(), (-2,) + z]
    first = [(), (-1,)]
    middle = [(), (1,), (2,)]
    suffix = {concatenate(*w) for w in product(middle, last)}
    all_words = Counter(concatenate(*w) for w in product(first, middle, last))
    # The two double outputs are the protected ones. Keep the triple.
    assert sorted(all_words.values()) == [1] * 5 + [2, 2, 3]
    return sorted(v for v, n in all_words.items() if n != 2), suffix


def enumerate_matches(z):
    p, r = block(())
    q, s = block(z)
    # Attach to each possible equality its required translation.
    t = {(i, j): concatenate(inverse(j), i) for i, j in product(p, q)}
    rejected = {concatenate(inverse(j), i) for i, j in product(r, s)}
    ok = {ij: k for ij, k in t.items() if k not in rejected}
    assert len(set(ok.values())) == len(ok)

    def consistent(u, v):
        return normalized(concatenate(inverse(ok[u]), ok[v])) not in FORBIDDEN

    assert all(normalized(concatenate(inverse(ok[u]), ok[v])) for u, v in combinations(ok, 2))
    conflicts = sum(not consistent(u, v) for u, v in combinations(ok, 2))
    candidates = survivors = 0
    for left in combinations(p, 3):
        for right in permutations(q, 3):
            pairs = list(zip(left, right))
            if any(pair not in ok for pair in pairs):
                continue
            candidates += 1
            if all(consistent(u, v) for u, v in combinations(pairs, 2)):
                survivors += 1
    print(
        "second ratio",
        (-2,) + z,
        "cells",
        len(ok),
        "conflicts",
        conflicts,
        "matchings of size three",
        candidates,
        "survivors",
        survivors,
    )
    assert (len(ok), conflicts, candidates, survivors) == ((13, 54, 96, 0) if z else (12, 44, 72, 0))


if __name__ == "__main__":
    assert () not in FORBIDDEN
    assert normalized((1, 1, -2, 1, 2)) in FORBIDDEN
    assert normalized((1, 1, 2, 2, -1, 2)) not in FORBIDDEN
    enumerate_matches(())
    enumerate_matches((1,))
    print("PASS no three simultaneous contacts")
