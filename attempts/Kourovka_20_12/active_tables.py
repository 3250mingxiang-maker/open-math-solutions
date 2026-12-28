"""Mark the two cuts simultaneously for (4,4,4) and (3,5,4).

Digits in one field are the middle indices of one marked product.
With two fields the row pairs are 01,23. With three fields the pairs
are 01,02,12, with a third digit for row 3 on a triple support.
The final row is unrestricted in a three-field right table for (3,5,4).
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRIANGLE = ((0, 1), (0, 2), (1, 2))
FOURS = (4, 4, 4)
MIXED = (3, 5, 4)


def patterns(size):
    if size == FOURS:
        return [(-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, 0)]
    if size == MIXED:
        return [(0, -1), (0, 0)]
    raise ValueError(size)


@lru_cache(maxsize=None)
def renamings(k):
    triples = set(TRIANGLE[:k])
    return [p for p in permutations(range(3)) if triples ==
            {tuple(sorted((p[i], p[j]))) for i, j in triples}]


def variants(k, marks):
    if k < 0:
        yield tuple(sorted(tuple(sorted(e)) for e in marks))
        return
    for p in renamings(k):
        images = []
        for i, j in TRIANGLE:
            a, b = p[i], p[j]
            e = marks[TRIANGLE.index(tuple(sorted((a, b))))]
            images.append(e if a < b else (e[1], e[0], *e[2:]))
        yield tuple(images)


@lru_cache(maxsize=250000)
def rename(k, marks, perm):
    changed = tuple(tuple(perm[i] for i in e) for e in marks)
    return min(variants(k, changed))


def side(n, m, k):
    if k < 0:
        assert n == 4
        for x, y in product(combinations(range(m), 2), repeat=2):
            if x <= y:
                yield x, y
        return
    assert 0 <= k <= 2 and (k == 0 or n == m == 4)
    entries = [tuple(permutations(range(m), length)) for length in (2, 3)]
    for x, y, z in product(*(entries[i < k] for i in range(3))):
        # Shared rows use different cells at different marks.
        if x[0] == y[0] or x[1] == z[0] or y[1] == z[1] or (k == 2 and x[2] == y[2]):
            continue
        marks = x, y, z
        if n == 3 and len({tuple(sorted(e)) for e in marks}) < 3:
            continue
        if marks == min(variants(k, marks)):
            yield marks


def cells(marks):
    pairs = ((0, 1), (2, 3)) if len(marks) == 2 else TRIANGLE
    for (i, j), e in zip(pairs, marks, strict=True):
        yield tuple(zip((i, j, 3)[:len(e)], e, strict=True))


@lru_cache(maxsize=None)
def occupied(n, marks):
    used = [set() for _ in range(n)]
    for edge in cells(marks):
        for i, a in edge:
            used[i].add(a)
    return used


def possible(marks, other):
    # The third digit appears only for a forced full support in 444.
    return all(sum(row.isdisjoint(e) for row in other) >= len(e) - 1 for e in marks)


def pairs(size):
    l, m, r = size
    perms = list(permutations(range(m)))
    for k, h in patterns(size):
        rights = list(side(r, m, h))
        for X in side(l, m, k):
            if min(rename(k, X, p) for p in perms) < X:
                continue
            keep = [p for p in perms if rename(k, X, p) == X]
            for Y in rights:
                if not possible(Y, occupied(l, X)) or not possible(X, occupied(r, Y)):
                    continue
                if min(rename(h, Y, p) for p in keep) < Y:
                    continue
                if l == r and k == h and any((rename(h, Y, p), rename(k, X, p)) < (X, Y)
                                             for p in perms):
                    continue
                yield X, Y


def describe(pair):
    return " | ".join(" ".join("".join(map(str, edge)) for edge in marks) for marks in pair)


def parse(line):
    return tuple(tuple(tuple(map(int, e)) for e in section.split()) for section in line.split(" | "))


def path(size):
    return HERE / ("marks-" + "".join(map(str, size)) + ".txt")


def build(check=False):
    for size in (FOURS, MIXED):
        data = list(pairs(size))
        encoded = "".join(describe(case) + "\n" for case in data)
        assert [parse(s) for s in encoded.splitlines()] == data
        output = path(size)
        if check:
            assert output.read_bytes() == encoded.encode("ascii")
        else:
            output.write_bytes(encoded.encode("ascii"))
        print(size, len(data), "normalized table pairs")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    build(ap.parse_args().check)
