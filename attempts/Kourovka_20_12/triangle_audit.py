"""Independent enumeration of necessary active patterns for (3,m,3).

No SAT library or search code is imported. Count the orbits of all
labelled pairs of triangles by their sizes. Reconstruct deficient row
pairs with bit masks and branch in another order. Compare the terminal
patterns with the actual input read by the SAT driver.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
import json
from math import perm
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAIRS = ((0, 1), (0, 2), (1, 2))


def choices(m):
    labels = list(permutations(range(m), 2))
    for p, q, r in product(labels, repeat=3):
        if len({frozenset(e) for e in (p, q, r)}) != 3:
            continue
        if p[0] != q[0] and p[1] != r[0] and q[1] != r[1]:
            yield p, q, r


def standardize(seq):
    d = list(dict.fromkeys(seq))
    return tuple(d.index(v) for v in seq)


@lru_cache(maxsize=None)
def turns(T):
    table = {s: e for s, e in zip(PAIRS, T, strict=True)}
    table.update({s[::-1]: e[::-1] for s, e in zip(PAIRS, T, strict=True)})
    return frozenset(
        table[i, j] + table[i, k] + table[j, k] for i, j, k in permutations(range(3))
    )


@lru_cache(maxsize=None)
def first(T):
    return min(map(standardize, turns(T)))


def grouped(t):
    return tuple(zip(t[::2], t[1::2], strict=True))


def all_orders(x, y):
    for a in turns(x):
        for b in turns(y):
            yield standardize(a + b)
            yield standardize(b + a)


def good_order(x, y, limit):
    # The smaller side comes first. Only orientations attaining that
    # minimum need to be followed by the other side.
    for left, right in ((x, y), (y, x)):
        if first(left) < limit[:6]:
            return False
        if first(left) == limit[:6]:
            for a in turns(left):
                if standardize(a) == limit[:6]:
                    if any(standardize(a + b) < limit for b in turns(right)):
                        return False
    return True


def universe(m):
    raw = list(choices(m))
    marked = 0
    seeds = []
    # Fix a normalized first triangle, then try every labelled second triangle.
    for a in sorted(set(map(first, raw))):
        x = grouped(a)
        for y in raw:
            t = a + sum(y, ())
            if standardize(t) != t or not good_order(x, y, t):
                continue
            orbit = set(all_orders(x, y))
            assert min(orbit) == t
            marked += len(orbit) * perm(m, len(set(t)))
            seeds.append(t)
    assert sorted(set(seeds)) == seeds
    assert marked == len(raw)**2
    print(m, "labelled pairs", marked, "orbits", len(seeds), flush=True)
    return seeds


def blocked(side):
    # Mask of occupied rows for each middle label.
    masks = [0] * 6
    for (i, j), bucket in zip(PAIRS, side, strict=True):
        for a, b in bucket:
            masks[a] |= 1 << i
            masks[b] |= 1 << j
    return masks


def extra(side, k, m, masks):
    i, j = PAIRS[k]
    keys = {frozenset(e) for row in side for e in row}
    for a, b in product(range(m), repeat=2):
        if a == b or frozenset((a, b)) in keys:
            continue
        if masks[a] >> i & 1 or masks[b] >> j & 1:
            continue
        yield a, b


def extend(t, state, m):
    masks = list(map(blocked, state))
    missing = []
    for s in (1, 0):
        for k, bucket in enumerate(state[s]):
            cap = 0
            for a, b in bucket:
                options = 7 ^ (masks[1-s][a] | masks[1-s][b])
                if not options:
                    return
                cap += options.bit_count()
            if cap < 2:
                assert len(bucket) == 1
                missing.append((s, k))
    if not missing:
        for x in product(*state[0]):
            for y in product(*state[1]):
                if not good_order(x, y, t):
                    return
        yield tuple(tuple("".join(map(str, e)) for e in row) for side in state for row in side)
        return
    s, k = missing[0]
    for e in extra(state[s], k, m, masks[s]):
        state[s][k].append(e)
        yield from extend(t, state, m)
        state[s][k].pop()


def enumerate_certificates(m):
    for t in universe(m):
        state = [[[e] for e in grouped(z)] for z in (t[:6], t[6:])]
        yield from extend(t, state, m)


def check(records, need):
    got = []
    for F, Q in records:
        assert len(F) == len(Q) == 3
        got.append(tuple(tuple(bucket) for bucket in F + Q))
    assert len(got) == len(set(got)) and set(got) == need


def run():
    catalog = HERE / "triangles.json"
    records = json.loads(catalog.read_bytes())
    for m in (4, 5, 6):
        certs = list(enumerate_certificates(m))
        assert len(certs) == len(set(certs))
        print(m, "terminal patterns", len(certs),
              sorted(Counter(sum(map(len, x)) for x in certs).items()), flush=True)
    need = set(certs)
    check(records, need)
    for bad in (records[1:], records + [records[0]], records[1:] + [records[1]]):
        try:
            check(bad, need)
        except AssertionError:
            continue
        raise RuntimeError("accepted corrupted catalogue")
    print("PASS independent coverage and negative controls", sha256(catalog.read_bytes()).hexdigest())


if __name__ == "__main__":
    run()
