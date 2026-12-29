"""Audit the Round 4 records, with the earlier provenance checks.

The proofs are in solution.md. This script checks artifacts and accounting,
without rerunning Lean or computing fresh determinants or the old GMP sieve.
"""
import json
import re

from audit_round3 import check_lean, check_runs, home, logs, middle, read, records


def lean_absorption():
    source = read("Absorb.lean")
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by)\b", source)
    names = re.findall(r"^#print axioms (\w+)$", source, re.M)
    assert names == ["batch_choice", "double_fiber", "avoid_double", "potential", "avoid",
                     "release", "assigned_good", "reindex", "absorb"]
    reports = read("Absorb.lean.log").strip().splitlines()
    assert len(names) == len(reports)
    for name, line in zip(names, reports):
        expected = ("[propext, Quot.sound]" if name == "assigned_good" else
                    "[propext, Classical.choice, Quot.sound]")
        assert line == f"'Kourovka.«20.100».Absorb.{name}' depends on axioms: {expected}"
    print("PASS deterministic absorption source and nine standard axiom reports")


def new_runs():
    tests = {
        "thresholds4": [
            "rounding variance", "centered fractional correction", "count tails for all request sizes at 2^56",
            "marginal probabilities and collision bounds",
            "absorption capacity at 2^56", "four-edge repair at 2^46",
            "N >= 2^48, d/N >= 1/100", "all Round 4 numerical inequalities"],
        "verify_absorb4": [
            "2 internal, 14 cross", "even cycle lengths 4..500",
            "1944 symbolic cases and 16254 disjoint template pairs",
            "54 cycles, anchored comparisons 15174 ordinary, 1470 exceptional",
            "112 complete parameter sweeps", "840 instances, 581 with fully disjoint vertices",
            "54144 vertex/state pairs", "30 tables with 10 exact iterations each",
            "800 in 80 runs, forbidden right choices 400"],
        "cut4": [
            "old ranks 9 10, nine-row integer certificate for 4 times the target",
            "expanded span cases 16"],
        "verify_cut4": [
            "independent 7! expansions for all 26 rows and exact two-block certificate",
            "quotient determinants 6..13 4320 nonzero main 3600 nonzero correction 540"],
    }
    for name, pieces in tests.items():
        record = read(name + ".log")
        assert "Traceback" not in record and all(piece in record for piece in pieces), name
        for line in record.splitlines():
            assert line.startswith("PASS ") or (name == "cut4" and line.startswith("n ")), line
    runs = re.findall(r"^n (\d+) D (\d+) rows (\d+) columns per block (\d+) ranks (\d+) (\d+)$",
                      read("cut4.log"), re.M)
    rows = [tuple(map(int, row)) for row in runs]
    assert [(n, d) for n,d,*_ in rows] == [
        (n,d) for n in range(6,13) for d in range((n+1)//2+2,n)]
    assert all(r == a and 0 < r <= min(b,2*c) for n,d,b,c,r,a in rows)
    assert (7,6,26,16,20,20) in rows
    print("PASS Round 4 inequality, rearrangement, span and determinant logs")


def report():
    data = json.loads(read("RESULT.json"))
    assert data["problem_id"] == "Kourovka_20_100" and data["round"] == 4
    assert data["status"] == "PARTIAL_PROGRESS" and data["direction"] == "open"
    assert data["hard_barrier"] is False and data["lean_verified"] is False
    assert data["python_verified"] is True
    assert all(s in data["summary"] for s in ("16,384", "2^56", "2,048"))
    files = data["files"]
    assert len(files) == len(set(files))
    for name in files:
        assert (home/name).is_file(), name
        if name.endswith(".py"):
            compile(read(name), name, "exec")
    source = read("solution.md")
    assert all(s in source for s in ("Round 4 · PARTIAL_PROGRESS", r"1\le n\le16384",
                                    r"N=p-1<\min(5n/2,2^{56})", r"n+2049\le N"))
    assert sorted(map(int, re.findall(r"\\tag\{(\d+)\}", source))) == list(range(1,31))
    assert source.count(r"\[") == source.count(r"\]")
    assert source.count(r"\(") == source.count(r"\)")
    for path in re.findall(r"\]\(([^()]+)\)", source):
        if "://" not in path:
            assert (home/path).exists(), path
    print("PASS Round 4 metadata, manifest, Python syntax, tags 1..30 and links", len(files), "files")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check_lean()
    check_runs(44)
    middle()
    records()
    logs()
    lean_absorption()
    new_runs()
    report()
