"""Coverage and mutation checks for the two marked-table computations.

Does not import any solver or generator. The per-formula verifier is in
table_checks.py. Use replay-twelve.sh to regenerate proof-checked rows
and compare all of their digests, including the two auxiliary cases.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from table_checks import catalogue

HERE = Path(__file__).resolve().parent
FIELDS = ("variables", "clauses", "structural", "substitution", "overlap",
          "derivation", "refinements", "slow", "hints")
KEYS = ("354", "444w", "444")


def supplemental():
    """Check that the last branch is exactly 0 and 5 and has its stated supports."""
    rows = catalogue((4, 4, 4))
    ids = [i for i, pair in enumerate(rows) if all(len(s) == 2 and s[0] == s[1] for s in pair)]
    assert ids == [0, 5]
    assert [rows[i] for i in ids] == [
        (("01", "01"), ("02", "02")), (("01", "01"), ("23", "23"))]
    assert all(all(len(s) == 2 for s in row) == (i < 16) for i, row in enumerate(rows))
    assert all(len(rows[i][0]) == 2 and tuple(map(len, rows[i][1])) == (2, 2, 2)
               for i in range(16, 127))

    # For each support family with the original matching, exclude a
    # triangle and any other perfect matching. Verify the implication
    # used by the final clauses without selecting a crossing edge.
    marked = [frozenset((0, 1)), frozenset((2, 3))]
    cross = [frozenset(e) for e in combinations(range(4), 2) if frozenset(e) not in marked]
    result = Counter()
    for mask in range(16):
        extra = [e for j, e in enumerate(cross) if (mask >> j) & 1]
        family = marked + extra
        if any(not (e & f) for e, f in combinations(extra, 2)):
            result["second matching"] += 1
            continue
        if any(len(set.union(*map(set, t))) == 3 for t in combinations(family, 3)):
            result["triangle"] += 1
            continue
        for e in marked:
            assert any(all(i in f for f in family if f != e) for i in range(4) if i not in e)
        result["retained"] += 1
    assert result == {"retained": 5, "triangle": 4, "second matching": 7}
    print("PASS conditional support check", sorted(result.items()))
    return ids


def digest(text):
    assert len(text) == 64 and bytes.fromhex(text).hex() == text


def record(line, tag, index):
    fields = line.split()
    assert line == " ".join(fields)
    assert fields[:2] == [tag, str(index)]
    steps = int(fields[2])
    assert str(steps) == fields[2] and 0 <= steps <= 8
    digest(fields[3])
    totals = Counter(records=1, eliminations=steps)
    if fields[4] == "inconsistent":
        assert len(fields) == 5 and tag != "444w"
        totals["inconsistent"] = 1
        return totals
    assert fields[4] == "proved" and len(fields) == 15
    digest(fields[-1])
    numbers = [int(n) for n in fields[5:-1]]
    assert list(map(str, numbers)) == fields[5:-1]
    row = dict(zip(FIELDS, numbers, strict=True))
    assert min(numbers) >= 0 and min(row[k] for k in ("variables", "structural", "hints")) > 0
    assert row["clauses"] == sum(row[k] for k in ("structural", "substitution",
                                                  "overlap", "derivation"))
    assert row["slow"] <= row["refinements"]
    assert row["refinements"] <= row["clauses"] - row["structural"]
    assert row["slow"] <= row["derivation"] + row["overlap"] + row["substitution"]
    if steps == 0 and row["derivation"] == 0:
        assert fields[3] == sha256(json.dumps([[], {}], separators=(",", ":")).encode()).hexdigest()
    totals["proved"] = 1
    totals.update(row)
    return totals


def collect(lines, tag, indices):
    assert len(lines) == len(indices)
    totals = Counter()
    for line, index in zip(lines, indices, strict=True):
        totals.update(record(line, tag, index))
    assert totals["records"] == totals["proved"] + totals["inconsistent"]
    return totals


def reject(fn):
    try:
        fn()
    except (AssertionError, ValueError, IndexError):
        return
    raise RuntimeError("accepted a corrupted record")


def controls(lines, tag, ids):
    reject(lambda: collect(lines[:-1], tag, ids))
    reject(lambda: collect([*lines, lines[-1]], tag, ids))
    reject(lambda: collect([lines[1], lines[0], *lines[2:]], tag, ids))
    k = next(j for j, line in enumerate(lines) if line.split()[4] == "proved")
    for i, word in [(0, "other"), (1, "-1"), (2, "9"), (3, "0"), (4, "unknown"),
                    (6, "0"), (7, "-1"), (12, "9999999999"), (13, "0"), (14, "g"*64)]:
        changed = lines[k].split()
        changed[i] = word
        reject(lambda: record(" ".join(changed), tag, ids[k]))
    other = next((s for s in lines if s.endswith("inconsistent")), None)
    if other:
        reject(lambda: record(other + " proved", tag, int(other.split()[1])))


def run(directory, only, complete=False):
    ids = supplemental()
    specifications = {"354": range(1336), "444w": ids, "444": range(730)}
    # Half-open intervals, only fully recorded and checked rows. The two
    # wide-label proofs do not discharge either main case.
    if not complete:
        specifications.update({
            "354": [*range(8), *range(149, 262)],
            "444": [*range(6, 11), *range(16, 29), *range(127, 730)],
        })
    assert len(catalogue((3, 5, 4))) == 1336 and len(catalogue((4, 4, 4))) == 730
    overall = Counter()
    for tag in KEYS:
        if only is not None and only != tag:
            continue
        suffix = "" if complete or tag == "444w" else "-partial"
        data = (directory / ("trace-" + tag + suffix + ".log")).read_bytes().replace(b"\r\n", b"\n")
        lines = data.decode("ascii").splitlines()
        assert data == ("\n".join(lines) + "\n").encode("ascii")
        totals = collect(lines, tag, specifications[tag])
        controls(lines, tag, specifications[tag])
        print(tag, sorted(totals.items()))
        print("PASS", tag, "mutations and row coverage", sha256(data).hexdigest())
        overall.update(totals)
    if only is None:
        assert overall["records"] == (2068 if complete else 744)
        scope = "full lists" if complete else "checkpoint only, 1324 main tables open"
        print("PASS", scope, sorted(overall.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=HERE)
    parser.add_argument("--only", choices=KEYS)
    parser.add_argument("--complete", action="store_true", help="require both full main lists")
    args = parser.parse_args()
    run(args.directory, args.only, args.complete)
