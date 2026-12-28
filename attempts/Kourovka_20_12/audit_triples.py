"""Audit actual DIMACS input independently of its producer.

The signed-letter and structural verifier in prior_audit.py uses only
the standard library. It never imports a SAT solver or generator.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from prior_audit import Earlier

HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=None)
def catalog(size):
    if size == (3, 6, 3):
        blob = (HERE / "triangles.json").read_bytes()
        assert sha256(blob).hexdigest() == "54f009ba43ca4eb234b39013c5a6be2d00cda9b59f094d0adda810cd19b15ece"
        return json.loads(blob)
    raise ValueError(size)


def arguments(size, index):
    record = catalog(size)[index]
    forced = []
    anchors = []
    if size == (3, 6, 3):
        for side, triangle in zip((0, 2), record, strict=True):
            a, b, _ = triangle
            anchors.append((0, tuple(map(int, a[0])), tuple(map(int, b[0]))))
            for (i, j), marks in zip(combinations(range(3), 2), triangle, strict=True):
                for entry in marks:
                    s, t = map(int, entry)
                    forced.append((side, i, s, j, t, sorted({0, 1, 2} - {i, j})))
    else:
        raise ValueError(size)
    return tuple(anchors), forced


def check(size, index, path, controls=False):
    orbit, edges = arguments(size, index)
    with path.open(encoding="ascii") as src:
        checker = Earlier(src)
        counts = checker.check(orbit, size, edges)
    assert sum(counts.values()) == checker.m
    if controls:
        data = path.read_text(encoding="ascii").splitlines()
        assert data[1] == "1 0"
        for line in (1, 2, len(data) - 1):
            wrong = data.copy()
            terms = wrong[line].split()
            terms[0] = str(-int(terms[0]))
            wrong[line] = " ".join(terms)
            try:
                Earlier(wrong).check(orbit, size, edges)
            except (AssertionError, ValueError, KeyError):
                continue
            raise RuntimeError(f"accepted altered clause {line}")
    return checker.n, checker.m, counts, sha256(path.read_bytes()).hexdigest()


def report(size, path):
    rows = path.read_text(encoding="ascii").splitlines()
    totals = Counter()
    label = "".join(map(str, size))
    assert len(rows) == len(catalog(size))
    for index, row in enumerate(rows):
        tag, i, n, m, structural, substitution, overlap, steps, slow, hints, digest = row.split()
        assert tag == label and int(i) == index
        assert len(digest) == 64 and digest == bytes.fromhex(digest).hex()
        stats = list(map(int, (n, m, structural, substitution, overlap, steps, slow, hints)))
        assert min(stats) >= 0 and min(stats[0], stats[2], stats[-1]) > 0
        assert stats[1] == sum(stats[2:5]) and stats[6] <= stats[5]
        totals.update(dict(zip(("variables", "clauses", "structural", "substitution", "overlap",
                                "refinements", "slow", "hints"), stats, strict=True)))
    print(size, "checked records", len(rows), sorted(totals.items()))
    print("sha256", sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs=3)
    parser.add_argument("path", type=Path, help="trace log, or a single CNF with --index")
    parser.add_argument("--index", type=int)
    args = parser.parse_args()
    if args.index is None:
        report(tuple(args.size), args.path)
    else:
        print(check(tuple(args.size), args.index, args.path))
