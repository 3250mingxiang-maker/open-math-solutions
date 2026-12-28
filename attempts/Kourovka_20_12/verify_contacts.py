"""Replay the three marked grids from scratch, including text LRAT proofs.

The optional case argument is for running the jobs separately.
The working directory is local to this attempt and contains no proof inputs.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

from pysat import __version__ as pysat_version
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
EXPECTED = {
    71: (4257, 968469, "40f33944ea004cf7782e2050fbb47cb8c5542f2efaaf027b8f2fba937c6b404f"),
    72: (5626, 1901195, "10fe5330039c2870ccf452cf617d88935654f30e34e2532b5777c80ff8646108"),
    85: (4667, 1266724, "c5adc16f6e4e12a31f513f90392af2ae6fc2698dd6776ec3663789a97c08acfd"),
}


def proof_controls(work, checker):
    """Accepted toy proof and rejected truncation, circular and missing hints."""
    test = work / "control.cnf"
    proof = work / "control.lrat"
    test.write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
    valid = "5 -2 0 2 4 0\n6 1 0 5 1 0\n7 0 6 5 3 0\n"
    for j, content in enumerate(
        (
            valid,
            valid.split("7 0")[0],
            valid.replace("2 4 0", "2 5 0"),
            valid.replace("6 5 3 0", "6 5 0"),
        )
    ):
        proof.write_text(content)
        p = subprocess.run([checker, test, proof], capture_output=True, text=True, check=False)
        if j == 0:
            assert p.returncode == 0 and p.stdout.startswith("PASS RUP")
        else:
            assert p.returncode == 1 and p.stderr.startswith("REJECT ")
    print("PASS proof controls, one valid and three invalid traces", flush=True)


def second_solver(path, n, m):
    """A fresh independent solver on exactly the checked clauses."""
    with Solver(name="kissat404") as solver, path.open(encoding="ascii") as src:
        # outside435.py reserves seven digits for the clause count.
        label, kind, variables, clauses = next(src).split()
        assert (label, kind, variables) == ("p", "cnf", str(n))
        assert clauses.isdecimal() and int(clauses, 10) == m
        for _ in range(m):
            *row, end = map(int, next(src).split())
            assert end == 0 and all(1 <= abs(i) <= n for i in row)
            solver.add_clause(row)
        assert next(src, None) is None
        assert solver.solve() is False
    print("Kissat 4.0.4 UNSAT", flush=True)


def replay(case):
    work = HERE / ".work" / f"contact-{case}"
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "formula.cnf"
    proof = work / "proof.lrat"
    checker = work / "check_rup"
    cadical = subprocess.check_output(["cadical", "--version"], text=True).strip()
    print(
        "case",
        case,
        "Python",
        sys.version.split()[0],
        "python-sat",
        pysat_version,
        "CaDiCaL",
        cadical,
        flush=True,
    )
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-O2",
            "-Wall",
            "-Wextra",
            "-pedantic",
            HERE / "check_rup.cpp",
            "-o",
            checker,
        ],
        check=True,
    )
    proof_controls(work, checker)
    subprocess.run(
        [sys.executable, "-B", "-u", HERE / "contact_search.py", str(case), cnf], check=True
    )
    n, m, digest = EXPECTED[case]
    assert sha256(cnf.read_bytes()).hexdigest() == digest
    print("DIMACS SHA256", digest, flush=True)
    subprocess.run(
        [sys.executable, "-B", "-u", HERE / "independent_audit.py", str(case), cnf, "--trees"],
        check=True,
    )
    # Refuse to reuse a prior proof in case an invocation fails to write one.
    with proof.open("wb"):
        pass
    with (work / "cadical.log").open("w") as log:
        p = subprocess.run(
            ["cadical", "--lrat", "--no-binary", cnf, proof],
            stdout=log,
            stderr=subprocess.STDOUT,
            check=False,
        )
    assert p.returncode == 20
    assert "s UNSATISFIABLE" in (work / "cadical.log").read_text().splitlines()
    print("CaDiCaL UNSAT", flush=True)
    subprocess.run([checker, cnf, proof], check=True)
    second_solver(cnf, n, m)
    assert sha256(cnf.read_bytes()).hexdigest() == digest
    print("PASS", case, n, m, "UNSAT x2 and checked RUP", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=sorted(EXPECTED), nargs="?")
    k = parser.parse_args().case
    for choice in [k] if k else sorted(EXPECTED):
        replay(choice)
