"""Complementary check for u outside the middle subgroup.

Run after verify_contacts.py. Keep only the structural clauses and positive
group implications, discard ALL amenability tests. Add three variables
for equality of the right cosets of the column representatives. The plain
DIMACS result is fully rechecked by independent_audit.py.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import subprocess
import sys
from hashlib import sha256
from itertools import combinations, product

from contacts import GRID_CASES, normal_form
from small_triples import canonical, inverse
from verify_contacts import EXPECTED, HERE, proof_controls, second_solver

OUTSIDE = {
    71: (4260, 824143, "a503827c09af7d37c88647d523d92636a8e8c3d1342249e44858597dda45ce85"),
    72: (5629, 1640010, "46e28f780c45d8c01d2c09931827f3c19ae9e1e7d5743c73a0097770eba121fe"),
    85: (4670, 1079794, "013bc3df984e1d6f06a8f81a3fa927b127cba3942dd8e461baac4b9eebe8a724"),
}


def extra(case, ids, n):
    A, B, C = normal_form(case)[:3]

    def compare(a, b):
        return ids[canonical(a + inverse(b))]

    block = [[a + b + c for a, b, c in product(rows, B, C)] for rows in (A[:2], A[2:])]
    # A half by itself has a singleton. It must be matched by the other.
    yield sorted({compare(s, t) for s, t in product(*block)})
    for w, i in ids.items():
        alphabet = list(map(abs, w))
        if alphabet.count(3) == 1 and max(alphabet) == 3:
            yield [-i]
    flags = [n + 1, n + 2, n + 3]
    for (j, k), f in zip(combinations(range(3), 2), flags, strict=True):
        first = product(A, B, C[2 * j : 2 * j + 2])
        second = product(A, B, C[2 * k : 2 * k + 2])
        for (a, b, c), (r, s, t) in product(first, second):
            equal = compare(a + b + c, r + s + t)
            same_row = (a in A[:2]) == (r in A[:2])
            yield [-equal, f if same_row else -f]
    for f in flags:
        yield [i if i == f else -i for i in flags]
    yield [-i for i in flags]


def build(case, original, output):
    n, m, digest = EXPECTED[case]
    assert sha256(original.read_bytes()).hexdigest() == digest
    names = original.with_suffix(".words").read_bytes()
    output.with_suffix(".words").write_bytes(names)
    ids = {}
    for row in names.splitlines():
        i, *w, z = map(int, row.split())
        assert z == 0 and tuple(w) not in ids
        ids[tuple(w)] = i
    count = 0
    with original.open("rb") as src, output.open("wb") as out:
        assert next(src).split() == [b"p", b"cnf", str(n).encode(), str(m).encode()]
        out.write(f"p cnf {n + 3} 0000000\n".encode())
        for j in range(1, m + 1):
            row = next(src)
            if j <= 42958 or any(int(t) > 0 for t in row.split()):
                out.write(row)
                count += 1
        assert next(src, None) is None
        print("Retained", count, "clauses before imposing coset conditions")
        for c in extra(case, ids, n):
            out.write((" ".join(map(str, c)) + " 0\n").encode())
            count += 1
        out.seek(0)
        out.write(f"p cnf {n + 3} {count:07d}\n".encode())
    return n + 3, count, sha256(output.read_bytes()).hexdigest()


def check(case):
    folder = HERE / ".work" / f"outside-{case}"
    folder.mkdir(parents=True, exist_ok=True)
    source = HERE / ".work" / f"contact-{case}" / "formula.cnf"
    target = folder / "formula.cnf"
    proof = folder / "proof.lrat"
    checker = folder / "check_rup"
    print("Outside J, case", case)
    n, m, digest = build(case, source, target)
    assert (n, m, digest) == OUTSIDE[case]
    print("DIMACS SHA256", digest)
    subprocess.run(
        [sys.executable, "-B", "-u", HERE / "independent_audit.py", str(case), target, "--outside"],
        check=True,
    )
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-pedantic",
            "-O2",
            HERE / "check_rup.cpp",
            "-o",
            checker,
        ],
        check=True,
    )
    proof_controls(folder, checker)
    with proof.open("wb"):
        pass
    with (folder / "cadical.log").open("w") as fh:
        code = subprocess.run(
            ["cadical", "--lrat", "--no-binary", target, proof],
            stdout=fh,
            stderr=subprocess.STDOUT,
            check=False,
        ).returncode
    assert code == 20 and "s UNSATISFIABLE" in (folder / "cadical.log").read_text().splitlines()
    print("CaDiCaL UNSAT", flush=True)
    subprocess.run([checker, target, proof], check=True)
    second_solver(target, n, m)
    assert sha256(target.read_bytes()).hexdigest() == digest
    print("PASS outside", case, n, m, "UNSAT x2 and checked RUP")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=GRID_CASES)
    check(parser.parse_args().case)
