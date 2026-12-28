"""Generate, check and discard one size-12 CNF and LRAT proof at a time.

Each printed row covers an independently checked clause stream, two
SAT engines, and a positive-hint proof terminating in the empty clause.
Rebuild consequences.so first. Use PYTHONHASHSEED=0.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
import os
from pathlib import Path
import subprocess

os.environ["KOUROVKA_NATIVE"] = "1"
from pysat.solvers import Solver
from avoid_search import Anchored, fast_refine, inverse, normalize
from contact_search import dimacs
from verify_contacts import proof_controls
import audit_triples

HERE = Path(__file__).resolve().parent


def input_cases(size):
    if size == (3, 6, 3):
        for entry in json.loads((HERE / "triangles.json").read_text()):
            data = [[[(int(e[0]), int(e[1])) for e in marks] for marks in side] for side in entry]
            anchors = [(0, a[0], b[0]) for a, b, _ in data]
            yield anchors, data
    else:
        raise ValueError(size)


def generate(size, anchors, data):
    d = normalize(*size, *anchors)
    A, B, C, _, _ = d
    v = Anchored()
    if size == (3, 6, 3):
        for side, L, M in ((data[0], A, B), (data[1], list(map(inverse, C)), list(map(inverse, B)))):
            for (i, j), row in zip(((0, 1), (0, 2), (1, 2)), side, strict=True):
                for a, b in row:
                    v.add(v.eq(L[i] + M[a], L[j] + M[b]))
                    for y in M:
                        v.add(-v.eq(L[i] + M[a], L[3 - i - j] + y))
    v.setup(d)
    n = 0 if not v.solver.solve() else fast_refine(v)
    assert v.solver.get_status() is False
    v.solver.delete()
    with Solver(name="glucose4", bootstrap_with=v.cnf) as solver:
        assert solver.solve() is False
    return v, n


def certify(cnf, work, checker, n, m, stream=False):
    command = ["cadical", "--lrat", "--no-binary", cnf]
    if stream:
        # Keep at most a pipe buffer of the text LRAT on disk-free Linux runs.
        # The consumer checks every line and requires EOF after an empty clause.
        read_end, write_end = os.pipe()
        with os.fdopen(read_end, "rb") as inp, os.fdopen(write_end, "wb") as out:
            with subprocess.Popen([checker, cnf, "/dev/stdin"], stdin=inp,
                                  stdout=subprocess.PIPE, text=True) as verifier:
                inp.close()
                try:
                    result = subprocess.run(command + [f"/dev/fd/{out.fileno()}"],
                                            pass_fds=(out.fileno(),), check=False,
                                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                finally:
                    out.close()
                proof = verifier.communicate()[0].strip()
                assert verifier.returncode == 0
    else:
        lrat = work / "proof.lrat"
        lrat.write_bytes(b"")
        result = subprocess.run(command + [lrat], check=False, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        proof = subprocess.check_output([checker, cnf, lrat], text=True).strip()
    assert result.returncode == 20 and b"s UNSATISFIABLE" in result.stdout.splitlines()
    fields = proof.split()
    assert fields[:6] == ["PASS", "RUP", str(n), "variables", str(m), "clauses"]
    assert fields[7:] == ["hints"] and int(fields[6]) > 0
    return int(fields[6])


def run(size, start, stop):
    tag = "".join(map(str, size))
    cases = list(input_cases(size))
    if stop is None:
        stop = len(cases)
    assert 0 <= start < stop <= len(cases)
    folder = HERE / ".work" / f"check-{tag}-{start}"
    folder.mkdir(parents=True, exist_ok=True)
    checker = folder / "check_rup"
    subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-pedantic",
                    HERE / "check_rup.cpp", "-o", checker], check=True)
    proof_controls(folder, checker)
    cnf = folder / "formula.cnf"
    with (folder / "results.log").open("w", buffering=1, encoding="ascii") as log:
        for i in range(start, stop):
            v, rounds = generate(size, *cases[i])
            dimacs(cnf, v.pool.top, v.cnf)
            n, m, counts, digest = audit_triples.check(size, i, cnf, controls=i == 0)
            assert n == v.pool.top and m == len(v.cnf)
            hints = certify(cnf, folder, checker, n, m)
            row = (tag, i, n, m, counts["structural"], counts["substitution"], counts["overlap"],
                   rounds, v.slow, hints, digest)
            print(*row, file=log)
            print(*row, flush=True)
            del v
    print("PASS", tag, "slice", start, stop, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs=3)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    a = parser.parse_args()
    run(tuple(a.size), a.start, a.stop)
