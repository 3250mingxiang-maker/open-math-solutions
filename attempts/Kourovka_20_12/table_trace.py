"""Replay both the signed implications and a propositional proof per table.

Run with PYTHONHASHSEED=0. Each completed row records SHA-256 digests of
the exact input bytes and the substitution/derivation witnesses. All
intermediate formulas stay inside .work. LRAT traces stream into check_rup.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

os.environ["KOUROVKA_NATIVE"] = "1"
from pysat.solvers import Solver
from active_tables import parse, path
from chain_audit import controls
from contact_search import dimacs
from table_checks import catalogue, inspect_table, negative_controls
from table_clauses import solve
from trace_triples import certify
from verify_contacts import proof_controls

HERE = Path(__file__).resolve().parent


def case(size, index, folder, checker, limit, test=False, joins=False, wide=False):
    pair = parse(path(size).read_text(encoding="ascii").splitlines()[index])
    search, rounds, steps = solve(size, pair, limit, joins, wide)
    extra = search.witnesses if search is not None else {}
    content = json.dumps([steps, extra], sort_keys=True, separators=(",", ":")).encode("ascii")
    (folder / "derivation.json").write_bytes(content)
    signed = sha256(content).hexdigest()
    tag = "".join(map(str, size))
    if wide:
        tag += "w"
    # Re-read the exported data. The checker does not use the search objects.
    moves, additional = json.loads((folder / "derivation.json").read_bytes())
    if search is None:
        assert inspect_table(size, index, moves, additional, wide=wide) is None
        return (tag, index, len(steps), signed, "inconsistent")
    cnf = folder / "formula.cnf"
    dimacs(cnf, search.pool.top, search.cnf)
    n, m, count, digest = inspect_table(size, index, moves, additional, cnf, wide)
    assert (n, m) == (search.pool.top, len(search.cnf))
    assert len(extra) == count["derivation"]
    if test:
        negative_controls(size, index, moves, additional, cnf, wide)
    if rounds >= 5000:
        print("CLAUSES CHECKED", tag, index, m, flush=True)
    with Solver(name="glucose4", bootstrap_with=search.cnf) as second:
        assert second.solve() is False
    slow = search.slow
    del search
    if rounds >= 5000:
        print("GLUCOSE CHECKED", tag, index, m, flush=True)
    hints = certify(cnf, folder, checker, n, m, stream=True)
    return (tag, index, len(steps), signed, "proved", n, m, count["structural"],
            count["substitution"], count["overlap"], count["derivation"], rounds, slow,
            hints, digest)


def run(size, start, stop, limit, joins=False, wide=False):
    assert os.environ.get("PYTHONHASHSEED") == "0"
    tag = "".join(map(str, size))
    total = len(catalogue(size))
    if stop is None:
        stop = total
    assert 0 <= start < stop <= total
    if wide:
        assert size == (4, 4, 4) and start in (0, 5) and stop == start+1
        tag += "w"
    folder = HERE / ".work" / f"tables-{tag}-{start}{'-joins' if joins else ''}"
    folder.mkdir(parents=True, exist_ok=True)
    checker = folder / "check_rup"
    subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-pedantic",
                    HERE / "check_rup.cpp", "-o", checker], check=True)
    proof_controls(folder, checker)
    controls()
    test = True
    with (folder / "results.log").open("w", buffering=1, encoding="ascii") as log:
        for i in range(start, stop):
            print("START", tag, i, flush=True)
            row = case(size, i, folder, checker, limit, test, joins, wide)
            if row[4] == "proved":
                test = False
            print(*row, file=log)
            print(*row, flush=True)
    print("PASS", tag, "slice", start, stop, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs=3)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--limit", type=int, default=1000000)
    parser.add_argument("--joins", action="store_true", help="use compiled overlap discovery")
    parser.add_argument("--wide", action="store_true",
                        help="any three lifts at either cut in a double-parallel table")
    args = parser.parse_args()
    run(tuple(args.size), args.start, args.stop, args.limit, args.joins, args.wide)
