"""Regenerate the two lean inputs with CaDiCaL 2.1.2 from Lean 4.36.0.

Only the Python standard library and a C++17 compiler are used. No learned
clause or solver decision is taken on trust. The text files behind the
generated Lean modules are checked against horn-hashes.txt for repeatability.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE / ".work" / "horn"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def hashes(root, only=None):
    checked = 0
    for line in (HERE / "horn-hashes.txt").read_text().splitlines():
        value, name = line.split()
        if only is not None and name not in only:
            continue
        actual = digest(root / name)
        if actual != value:
            raise ValueError(f"{name} has SHA256 {actual}, expected {value}")
        checked += 1
    assert checked == (103 if only is None else len(only))
    if only is None:
        print("SHA256 verified", checked, "files", flush=True)


def run(args):
    subprocess.run(args, cwd=HERE, check=True)


def generate(root):
    root.mkdir(exist_ok=True, parents=True)
    solver = subprocess.check_output(["cadical", "--version"], text=True).strip()
    assert solver == "2.1.2", solver
    print("CaDiCaL", solver, "with --plain --lrat --no-binary", flush=True)
    checker = root / "check_rup"
    run(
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
        ]
    )
    for z in ["71", "72"]:
        print("Case", z, flush=True)
        d = root / z
        out = root / "generated"

        def script(name, *extra, case=z, folder=d):
            run([sys.executable, "-B", HERE / f"horn_{name}.py", case, folder, *extra])

        script("problem")
        hashes(root, {z + "/atoms.txt", z + "/formula.cnf"})
        source = d / "formula.cnf"
        proof = d / "proof.lrat"
        with (d / "cadical.log").open("w") as log:
            r = subprocess.run(
                ["cadical", "--plain", "--lrat", "--no-binary", source, proof],
                stdout=log,
                stderr=subprocess.STDOUT,
                check=False,
            )
        assert r.returncode == 20
        hashes(root, {z + "/proof.lrat"})
        run([checker, source, proof])
        run([sys.executable, "-B", HERE / "horn_trim.py", d])
        run([checker, d / "use.cnf", d / "use.lrat"])
        hashes(root, {z + "/use.cnf", z + "/use.lrat"})
        script("pages", out)
        script("algebra", out)
        script("stops", out)
        script("seeds", out)
    hashes(root)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--check", action="store_true", help="only check existing files against the manifest"
    )
    p.add_argument("--work", type=Path, default=ROOT)
    opt = p.parse_args()
    if opt.check:
        hashes(opt.work.resolve())
    else:
        generate(opt.work.resolve())
