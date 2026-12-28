"""Generate the full (4,3,5) contact formulas using Python group operations.

This is the discovery pass, including the explicit four extra consequences
used in case 72. It needs no compiled word helper or saved solver state.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from contacts import GRID_CASES, in_H, obstruction, prepared
from portable import eliminable
from replay import pivot_image
from small_triples import canonical, inverse, rotations


def pivot_clauses(ws):
    """i is an equation reducing H to two generators. Empty word has index 0."""
    assert ws[0] == ()
    for i, p in enumerate(ws):
        if not eliminable(p):
            continue
        classes = {}
        for j, w in enumerate(ws):
            if j == i:
                continue
            r = pivot_image(p, w)
            if obstruction(r):
                # Avoid listing a binary incompatibility in both orders.
                if i < j or not eliminable(w) or not obstruction(pivot_image(w, p)):
                    yield i, j, -1
            elif r in classes:
                yield i, j, classes[r]
            else:
                classes[r] = j


def overlaps(ws):
    """Find short consequences of two relators with a common prefix."""
    buckets = defaultdict(list)
    table = {w: i for i, w in enumerate(ws)}
    assert len(table) == len(ws)
    for i, w in enumerate(ws):
        for t in sorted(rotations(w)):
            for j in range(min(2, len(w)), len(w) + 1):
                buckets[t[:j]].append((i, t[j:]))
    result = set()
    for bucket in buckets.values():
        for (i, a), (j, b) in combinations(bucket, 2):
            if i == j or len(a) + len(b) > 8:
                continue
            if a and b and (a[0] == b[0] or a[-1] == b[-1]):
                continue
            t = canonical(a + inverse(b))
            if t in table:
                # Any two of the three identities imply the remaining one.
                result.add(tuple(sorted((i, j, table[t]))))
            elif 3 not in t and -3 not in t and obstruction(t):
                result.add((-1, i, j))
    return sorted(result)


def last_four(v):
    """Discovered by checking the true words in the last two trial models."""

    def word(s):
        return tuple({"x": 1, "y": 2, "X": -1, "Y": -2}[a] for a in s)

    for a, b, c in [
        ("XXYxxy", "XXYXyXy", "Yxxxx"),
        ("YYxxY", "YXyXyXX", None),
        ("XYxxY", "XYxyXyX", "Yx"),
        ("XXyxy", "XXYYxy", "Y"),
    ]:
        p, q = word(a), word(b)
        r = canonical(inverse(p) + q)
        i, j = v.rel[canonical(p)], v.rel[canonical(q)]
        if c is None:
            assert r == word("YxYxYxxYxx") and obstruction(r)
            v.add(-i, -j)
        else:
            assert r == word(c)
            v.add(-i, -j, v.rel[r])


def full(case):
    v = prepared(case)
    ws, ids = zip(*in_H(v))
    print("case", case, "before saturation", len(v.cnf), "H words", len(ws), flush=True)
    for i, j, r in pivot_clauses(ws):
        if r < 0:
            v.add(-ids[i], -ids[j])
        elif r == 0:
            v.add(-ids[i], ids[j])
        else:
            v.add(-ids[i], -ids[j], ids[r])
            v.add(-ids[i], -ids[r], ids[j])
    print("after elimination", len(v.cnf), flush=True)
    for i, j, k in overlaps(ws):
        if i < 0:
            v.add(-ids[j], -ids[k])
        elif not i:
            v.add(-ids[j], ids[k])
            v.add(-ids[k], ids[j])
        elif j == k:
            v.add(-ids[k], ids[i])
        elif i == j:
            v.add(-ids[i], ids[k])
        elif not any(eliminable(ws[r]) for r in (i, j, k)):
            v.triangle(ids[i], ids[j], ids[k])
    if case == 72:
        last_four(v)
    return v


def dimacs(path, nvars, clauses):
    with path.open("w", encoding="ascii", newline="\n") as out:
        print("p cnf", nvars, len(clauses), file=out)
        for c in clauses:
            print(*c, 0, file=out)


def dictionary(path, rel):
    """Proposed meanings for the word variables, checked independently."""
    with path.open("w", encoding="ascii", newline="\n") as out:
        for w, i in rel.items():
            print(i, *w, 0, file=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=GRID_CASES)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    v = full(args.case)
    v.solver.delete()
    dimacs(args.output, v.pool.top, v.cnf)
    dictionary(args.output.with_suffix(".words"), v.rel)
    print("wrote", v.pool.top, "variables", len(v.cnf), "clauses")


if __name__ == "__main__":
    main()
