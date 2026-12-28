"""Regenerate the 84 earlier (4,3,5) exclusions and check new RUP traces.

Build consequences.so (or .dll on Windows) first. Each subset is independent
so that the longest job can run concurrently with the shorter ones.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import os
import subprocess
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path

os.environ["KOUROVKA_NATIVE"] = "1"
import avoid_search
import deeper
from contact_search import dimacs
from verify_contacts import proof_controls

HERE = Path(__file__).resolve().parent


def run(index):
    folder = HERE / ".work" / "prior"
    folder.mkdir(parents=True, exist_ok=True)
    work = folder / index
    work.mkdir(exist_ok=True)
    exe = work / "check_rup"
    subprocess.run(
        [
            "g++",
            "-O2",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-pedantic",
            HERE / "check_rup.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    proof_controls(work, exe)
    results = {}

    def record(k, variables, clauses):
        assert k not in results
        cnf = work / f"{k}.cnf"
        lrat = work / f"{k}.lrat"
        log = work / f"{k}.log"
        dimacs(cnf, variables, clauses)
        with lrat.open("wb"):
            pass
        with log.open("w") as out:
            job = subprocess.run(
                ["cadical", "--lrat", "--no-binary", cnf, lrat],
                stdout=out,
                stderr=subprocess.STDOUT,
                check=False,
            )
        assert job.returncode == 20 and "s UNSATISFIABLE" in log.read_text().splitlines()
        proof = subprocess.check_output([exe, cnf, lrat], text=True).strip()
        assert proof.startswith(f"PASS RUP {variables} variables {len(clauses)} clauses ")
        results[k] = (proof, sha256(cnf.read_bytes()).hexdigest())

    if index == "71":
        file = "deep-71.log"
        covered = [71]
    else:
        file = f"checked-435{index}.log"
        covered = list(range(71) if index == "a" else range(73, 85))
    with (folder / file).open("w", buffering=1) as output, redirect_stdout(output):
        if index == "71":
            deeper.run(71, record=record)
        else:
            avoid_search.run((4, 3, 5), covered[0], covered[-1] + 1, record=record)
    assert list(results) == covered
    for k, result in results.items():
        print(k, *result)
    print("PASS", len(results), "previous cases, two SAT engines plus checked CaDiCaL traces")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["a", "71", "b"])
    run(p.parse_args().part)
