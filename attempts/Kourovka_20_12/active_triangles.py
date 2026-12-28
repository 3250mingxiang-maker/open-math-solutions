"""Necessary incidence patterns if both outer sets have three elements.

The pairs of rows are 01, 02, 12 in that order. An edge (p,q) on
rows (i,j) records a grouped unique pair whose repeated coordinate
has exactly the two lifts at (i,p),(j,q). The second side always uses
the inverted reversed input. The order of the middle indices is common.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import json
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

PAIRS = ((0, 1), (0, 2), (1, 2))
CATALOG = Path(__file__).with_name("triangles.json")


def grow(m, t=(), limit=12):
    """Append directed pairs, using middle labels in order of first appearance."""
    i = len(t) % 6
    if len(t) == limit:
        yield t
        return
    for a in range(min(m, max(t, default=-1) + 2)):
        if i % 2 and t[-1] == a:
            continue
        # The two marks in one row must be at different cells.
        if (i == 2 and t[-2] == a) or (i == 4 and t[-3] == a) or (i == 5 and t[-2] == a):
            continue
        if i % 2 and any({a, t[-1]} == set(t[j:j + 2]) for j in range(len(t) - i, len(t) - 1, 2)):
            continue
        yield from grow(m, t + (a,), limit)


def rename(z):
    labels = {}
    return tuple(labels.setdefault(i, len(labels)) for i in z)


def index_maps():
    index = {}
    for k, (i, j) in enumerate(PAIRS):
        index[i, j] = 2*k, 2*k+1
        index[j, i] = 2*k+1, 2*k
    for p in permutations(range(3)):
        yield tuple(a for i, j in PAIRS for a in index[p[i], p[j]])


MAPS = tuple(index_maps())


@lru_cache(maxsize=120000)
def variants(t):
    return sorted(set(tuple(t[i] for i in p) for p in MAPS))


def minimal(t):
    for a, b in ((t[:6], t[6:]), (t[6:], t[:6])):
        for x in variants(a):
            w = rename(x)
            if w > t[:6]:
                continue
            if w < t[:6] or any(rename(x + y) < t for y in variants(b)):
                return False
    return True


def seed(t):
    return tuple(((t[j], t[j + 1]),) for j in (0, 2, 4))


def row_data(F):
    used = [set() for _ in range(3)]
    for edges, (i, j) in zip(F, PAIRS, strict=True):
        for a, b in edges:
            used[i].add(a)
            used[j].add(b)
    return used


def check(F, other):
    """Return a row pair needing another mark, or -1 for a blocked mark."""
    small = None
    for k, edges in enumerate(F):
        capacity = 0
        for a, b in edges:
            n = sum(a not in r and b not in r for r in other)
            if n == 0:
                return -1
            capacity += n
        if capacity < 2:
            small = k
    return small


def augment(F, k, m, occupied):
    i, j = PAIRS[k]
    used = {tuple(sorted(e)) for row in F for e in row}
    for p, q in permutations(range(m), 2):
        if p in occupied[i] or q in occupied[j] or tuple(sorted((p, q))) in used:
            continue
        yield F[:k] + (F[k] + ((p, q),),) + F[k + 1:]


def smaller_choice(F, Q, t):
    # Extra marks are genuine, so any of them could have been chosen first.
    for edges in product(*F, *Q):
        z = tuple(v for e in edges for v in e)
        if z != t and (rename(z) < t or not minimal_against(z, t)):
            return True
    return False


def minimal_against(z, t):
    return all(
        rename(x + y) >= t
        for a, b in ((z[:6], z[6:]), (z[6:], z[:6]))
        for x in variants(a) for y in variants(b)
    )


def complete(m, F, Q, t):
    U, V = row_data(F), row_data(Q)
    i, j = check(F, V), check(Q, U)
    if i == -1 or j == -1 or smaller_choice(F, Q, t):
        return
    # Every existing edge has capacity at least one. A deficient pair
    # therefore has exactly one marked edge with room for one witness.
    if i is not None:
        for E in augment(F, i, m, U):
            yield from complete(m, E, Q, t)
    elif j is not None:
        for E in augment(Q, j, m, V):
            yield from complete(m, F, E, t)
    else:
        yield F, Q


def cases(m):
    for x in grow(m, limit=6):
        if min(map(rename, variants(x))) != x:
            continue
        for t in grow(m, x):
            if minimal(t):
                yield from complete(m, seed(t), seed(t[6:]), t)


def records(m):
    for F, Q in cases(m):
        yield [[["".join(map(str, e)) for e in row] for row in side] for side in (F, Q)]


def encode(data):
    return "[\n" + ",\n".join(json.dumps(x, separators=(",", ":")) for x in data) + "\n]\n"


def run():
    outputs = {}
    for m in (4, 5, 6):
        data = list(records(m))
        outputs[m] = data
        counts = Counter(sum(map(len, F + Q)) for F, Q in data)
        print(m, "incidence patterns", len(data), "edges", sorted(counts.items()), flush=True)
    assert list(map(len, outputs.values())) == [0, 2, 363]
    assert CATALOG.read_text() == encode(outputs[6])
    print("PASS regenerated triangles.json")


if __name__ == "__main__":
    run()
