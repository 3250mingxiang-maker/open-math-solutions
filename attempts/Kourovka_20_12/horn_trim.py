"""Extract the ancestors of the terminal empty clause and renumber consecutively.

The resulting files are standard DIMACS and the positive-hint subset of LRAT.
They can be checked by check_rup.cpp before any Lean generation.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from mmap import ACCESS_READ, mmap
from pathlib import Path


def ancestors(path, m):
    needed = set()
    total = 0
    with path.open("rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as view:
        assert view[-1] == 10
        end = len(view) - 1
        while end > 0:
            start = view.rfind(b"\n", 0, end) + 1
            row = view[start:end]
            end = start - 1
            if b" d " in row:
                continue
            number, tail = row.split(b" ", 1)
            i = int(number)
            if needed and i not in needed:
                continue
            fields = tail.split()
            k = fields.index(b"0")
            assert i > m and (total > 0 or k == 0) and fields[-1] == b"0"
            hints = list(map(int, fields[k + 1 : -1]))
            assert hints and 0 < min(hints) <= max(hints) < i
            needed.add(i)
            needed.update(hints)
            total += 1
    assert total > 0 and len(needed) > total
    return {j: i for i, j in enumerate(sorted(needed), 1)}, total


def extract(d):
    with (d / "formula.cnf").open("rb") as src:
        p, cnf, n, m = next(src).split()
        assert (p, cnf) == (b"p", b"cnf")
        m = int(m)
        ids, learned = ancestors(d / "proof.lrat", m)
        h = len(ids) - learned
        used = 0
        with (d / "use.cnf").open("wb") as out:
            out.write(f"p cnf {int(n)} {h}\n".encode())
            for j, row in enumerate(src, 1):
                if j in ids:
                    used += 1
                    assert ids[j] == used
                    out.write(row)
        assert j == m and used == h
    refs = 0
    maxrefs = 0
    lits = 0
    maxlits = 0
    with (d / "proof.lrat").open("rb") as f, (d / "use.lrat").open("wb") as out:
        for row in f:
            if b" d " in row:
                continue
            i, tail = row.split(b" ", 1)
            i = int(i)
            if i not in ids:
                continue
            used += 1
            assert used == ids[i]
            xs = tail.split()
            k = xs.index(b"0")
            hints = [ids[int(t)] for t in xs[k + 1 : -1]]
            assert hints and max(hints) < used
            refs += len(hints)
            maxrefs = max(maxrefs, len(hints))
            lits += k
            maxlits = max(maxlits, k)
            out.write(
                b" ".join(
                    [str(used).encode(), *xs[: k + 1], *(str(r).encode() for r in hints), b"0\n"]
                )
            )
        assert used == len(ids) and not k
    print(
        "original",
        m,
        "input used",
        h,
        "learned",
        learned,
        "literals",
        lits,
        "max",
        maxlits,
        "hints",
        refs,
        "max",
        maxrefs,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    extract(parser.parse_args().dest)
