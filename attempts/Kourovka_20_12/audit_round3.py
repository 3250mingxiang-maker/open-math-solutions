"""Check orbit and log coverage, reference fidelity, axiom lists and guards.

A record audit, not a substitute for running the SAT and Lean checks.
Uses no search modules.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import re
import subprocess
import sys
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHAPES = {
    71: ((1, (0, 1), (0, 1)), (1, (0, 2), (0, 2))),
    72: ((1, (0, 1), (0, 1)), (1, (0, 2), (1, 2))),
    85: ((1, (0, 1), (0, 2)), (1, (1, 2), (1, 2))),
}
CONTACTS = {72: (5626, 1901195, 33834986), 85: (4667, 1266724, 43309786)}

GRIDS = {71: (4257, 968469, 12300274), **CONTACTS}


def reject(operation):
    try:
        operation()
    except (AssertionError, ValueError, KeyError):
        return
    raise RuntimeError("Accepted a corrupted record")


def orbits():
    edges = list(permutations(range(3), 2))
    anchors = {(0, i, j) for i, j in product(edges, repeat=2) if i < j}
    anchors |= {
        (1, i, j) for i, j in product(edges, repeat=2) if i <= j and i[0] < i[1] and j[0] < j[1]
    }

    def act(entry, g):
        kind, e, f = entry
        pairs = [(g[x], g[y]) for x, y in (e, f)]
        if kind:
            pairs = [tuple(sorted(t)) for t in pairs]
        return (kind, *sorted(pairs))

    orbit_sizes = Counter(
        min((act(a, g), act(b, g)) for g in permutations(range(3)))
        for a, b in product(anchors, repeat=2)
    )
    assert sum(orbit_sizes.values()) == 441 and len(orbit_sizes) == 86
    labels = sorted(orbit_sizes)
    assert all(labels[i] == shape for i, shape in SHAPES.items())
    print(
        "441 labelled anchor pairs, 86 orbits, sizes", sorted(Counter(orbit_sizes.values()).items())
    )
    return set(range(len(labels)))


def early(folder):
    results = {}
    for name, first, stop in [("checked-435a.log", 0, 71), ("checked-435b.log", 73, 85)]:
        text = (folder / name).read_text(encoding="utf-8-sig").splitlines()
        assert text[0] == f"sizes (4, 3, 5) normalized shapes 86 slice {first} {stop}"
        for i, line in zip(range(first, stop), text[2:-1], strict=True):
            k, variables, clauses, rounds, slow, result, times, _ = line.split()
            assert int(k) == i and (result, times) == ("UNSAT", "x2") and i not in results
            results[i] = tuple(map(int, (variables, clauses, rounds, slow)))
        assert text[-1].startswith("PASS (4, 3, 5)")
    lines = (folder / "deep-71.log").read_text(encoding="utf-8-sig").splitlines()
    left, right = SHAPES[71]
    assert lines[0] == f"index 71 anchors {left} {right} base 420 clauses 100647"
    assert lines[1].startswith("stage 0 pivots 32 new clauses 224511 seconds ")
    assert lines[2].startswith("stage 1 pivots 21 new clauses 145827 seconds ")
    assert len(lines) == 5
    assert lines[-2].startswith("CaDiCaL UNSAT 71 1277475 52435 466 ")
    assert lines[-1].startswith("PASS 71 1277475 52435 466 UNSAT x2 ")
    results[71] = (420, 1277475, 52435, 466)
    assert len(results) == 84
    return results


def check_new(k, lines):
    size, m, hints = GRIDS[k]
    assert lines[0].startswith(f"case {k} Python ")
    assert f"wrote {size} variables {m} clauses" in lines
    digests = {
        71: "40f33944ea004cf7782e2050fbb47cb8c5542f2efaaf027b8f2fba937c6b404f",
        72: "10fe5330039c2870ccf452cf617d88935654f30e34e2532b5777c80ff8646108",
        85: "c5adc16f6e4e12a31f513f90392af2ae6fc2698dd6776ec3663789a97c08acfd",
    }
    assert f"DIMACS SHA256 {digests[k]}" in lines
    trees = {
        71: "(163, 103, 103) [16789, 16789, 10609] 38840",
        72: "(163, 103, 103) [16789, 16789, 10609] 38665",
        85: "(181, 115, 115) [20815, 20815, 13225] 49044",
    }
    assert f"independent trees {k} {trees[k]}" in lines
    assert "degree 1 assignments 1 impossible tree images 0" in lines
    assert "degree 2 assignments 4 impossible tree images 0" in lines
    assert "degree 3 assignments 252 impossible tree images 27" in lines
    assert "PASS proof controls, one valid and three invalid traces" in lines
    assert "PASS negative controls for structural clauses and word implications" in lines
    (kinds,) = [
        dict(literal_eval(x.split(" clauses ", 1)[1]))
        for x in lines
        if x.startswith(f"PASS {k} {size} variables {m} clauses ")
    ]
    assert set(kinds) == {
        "elimination",
        "substitution",
        "three words",
        "rank two",
        "middle",
        "middle overlap",
    }
    assert sum(kinds.values()) + 42958 == m
    assert lines[-4:] == [
        "CaDiCaL UNSAT",
        f"PASS RUP {size} variables {m} clauses {hints} hints",
        "Kissat 4.0.4 UNSAT",
        f"PASS {k} {size} {m} UNSAT x2 and checked RUP",
    ]


def check_outside(k, lines):
    n, m, c, hints, digest = {
        71: (
            4260,
            824143,
            1732,
            2857924,
            "a503827c09af7d37c88647d523d92636a8e8c3d1342249e44858597dda45ce85",
        ),
        72: (
            5629,
            1640010,
            2128,
            4964322,
            "46e28f780c45d8c01d2c09931827f3c19ae9e1e7d5743c73a0097770eba121fe",
        ),
        85: (
            4670,
            1079794,
            2020,
            11069616,
            "013bc3df984e1d6f06a8f81a3fa927b127cba3942dd8e461baac4b9eebe8a724",
        ),
    }[k]
    assert lines[0] == f"Outside J, case {k}"
    assert f"DIMACS SHA256 {digest}" in lines
    assert f"Retained {m - c} clauses before imposing coset conditions" in lines
    assert f"Checked {c} outside conditions. No amenability test used." in lines
    assert "PASS negative controls for structural clauses and word implications" in lines
    assert "PASS proof controls, one valid and three invalid traces" in lines
    (kinds,) = [
        dict(literal_eval(x.split(" clauses ", 1)[1]))
        for x in lines
        if x.startswith(f"PASS {k} {n} variables {m} clauses ")
    ]
    assert set(kinds) == {"elimination", "substitution", "three words"}
    assert sum(kinds.values()) + c + 42958 == m
    assert lines[-4:] == [
        "CaDiCaL UNSAT",
        f"PASS RUP {n} variables {m} clauses {hints} hints",
        "Kissat 4.0.4 UNSAT",
        f"PASS outside {k} {n} {m} UNSAT x2 and checked RUP",
    ]
    return hints


def compare_semantics(checked):
    rows = (HERE / "prior-clauses.log").read_text().splitlines()
    assert rows[0] == "PASS earlier negative controls"
    counts = Counter()
    seen = set()
    for row in rows[1:-1]:
        k, n, m, rest = row.split(maxsplit=3)
        sizes, digest = rest.rsplit(" ", 1)
        k, n, m = int(k), int(n), int(m)
        assert checked[k] == (n, m, digest) and k not in seen
        seen.add(k)
        items = literal_eval(sizes)
        local = dict(items)
        assert items == sorted(local.items()) and sum(local.values()) == m
        assert "structural" in local and set(local) <= {"structural", "overlap", "substitution"}
        assert all(type(num) is int and num > 0 for num in local.values())
        counts.update(local)
    assert seen == set(checked)
    assert rows[-1] == f"PASS previous clause checks {sum(counts.values())} {sorted(counts.items())}"
    print("Matched CNF digests in semantic and RUP checks for all", len(seen), "earlier cases")
    print("Independent earlier clause counts", sorted(counts.items()))
    return sum(counts.values())


def traces(previous):
    checked = {}
    hints = 0
    for part, expected in [("a", list(range(71))), ("b", list(range(73, 85))), ("71", [71])]:
        rows = (HERE / f"trace-{part}.log").read_text().splitlines()
        assert rows[0] == "PASS proof controls, one valid and three invalid traces"
        assert (
            rows[-1]
            == f"PASS {len(expected)} previous cases, two SAT engines plus checked CaDiCaL traces"
        )
        for k, s in zip(expected, rows[1:-1], strict=True):
            tokens = s.split()
            assert len(tokens) == 10 and tokens[:3] == [str(k), "PASS", "RUP"]
            assert tokens[4:9:2] == ["variables", "clauses", "hints"]
            assert int(tokens[3]) >= previous[k][0] and int(tokens[5]) == previous[k][1]
            assert re.fullmatch("[0-9a-f]{64}", tokens[9]) and int(tokens[7]) > 0
            assert k not in checked
            checked[k] = (int(tokens[3]), int(tokens[5]), tokens[9])
            hints += int(tokens[7])
    assert set(checked) == set(previous)
    m = compare_semantics(checked)
    bad = checked.copy()
    bad[71] = checked[0]
    reject(lambda: compare_semantics(bad))
    print("Clauses in all 86 files", m + sum(t[1] for t in CONTACTS.values()))
    print("Earlier cases with fresh RUP traces", len(checked), "checked hints", hints)
    return hints


def short_coverage():
    fresh = set()
    outside = {}
    for i in GRIDS:
        text = (HERE / f"contact-{i}.log").read_text().splitlines()
        check_new(i, text)
        reject(lambda i=i, text=text: check_new(i, text[:-3] + text[-2:]))
        extra = (HERE / f"outside-{i}.log").read_text().splitlines()
        outside[i] = check_outside(i, extra)
        reject(lambda i=i, extra=extra: check_outside(i, extra[:-3] + extra[-2:]))
        fresh.add(i)

    assert fresh == set(SHAPES) == {71, 72, 85}
    print(
        "PASS 3/3 grids, main RUP hints",
        sum(r[2] for r in GRIDS.values()),
        "outside RUP hints",
        sum(outside.values()),
    )
    print(
        "Total hints in the six static proofs",
        sum(r[2] for r in GRIDS.values()) + sum(outside.values()),
    )


def coverage(repeated):
    universe = orbits()
    previous = early(HERE)
    if repeated:
        assert previous == early(repeated)
        print("Fresh results agree with all 84 previous records apart from timing")
    assert universe - set(previous) == {72, 85}
    hints = traces(previous)
    fresh = set(CONTACTS)

    def complete(done):
        assert set(previous).isdisjoint(done) and set(previous) | done == universe

    complete(fresh)
    for k in fresh:
        reject(lambda k=k: complete(fresh - {k}))
    action = (HERE / "actions435.log").read_text().splitlines()
    assert len(action) == 10
    for off, key in [(0, 72), (5, 85)]:
        assert action[off].startswith(f"case {key} multipliers ")
        for deg, count, excluded, tests in [
            (1, 1, 0, "unrestricted"),
            (2, 4, 0, "4"),
            (3, 252, 27, "225"),
        ]:
            prefix = f"degree {deg} transitive assignments {count} rejected by trees {excluded} SAT tests {tests} new clauses "
            assert (
                action[off + deg].startswith(prefix) and action[off + deg][len(prefix) :].isdecimal()
            )
    assert [s for s in action if s.startswith("PASS")] == [
        f"PASS {i} nontrivial actions tested by CaDiCaL and Glucose 229" for i in (72, 85)
    ]
    print(
        "Checked RUP hints across the 86 main formulas", hints + sum(t[2] for t in CONTACTS.values())
    )
    print("PASS 86/86. Missing cases or a deleted proof-check record are rejected.")


def check_lean():
    orig = (HERE / "original.lean").read_bytes().replace(b"\r\n", b"\n")
    assert (
        sha256(orig).hexdigest() == "0cb5e786ceb4383bc18fc19c1ce887f4d46f388af1e853a0e1c3e0b266af3c3e"
    )

    def definition(txt):
        return txt[txt.index("def HasUniqueNProd") :].split("\n\n")[0]

    assert definition(orig.decode()) == definition((HERE / "partial.lean").read_text())
    files = [line.split() for line in (HERE / "proof-order.txt").read_text().splitlines()]
    assert files[0] == ["base", "partial"] and files[-1] == ["final", "Reduction"]
    assert {label for label, _ in files} == {"base", "71", "72", "final"}
    assert sorted(files, key=lambda r: ["base", "71", "72", "final"].index(r[0])) == files
    proofs = {p.stem for p in HERE.glob("*.lean")} - {"original"}
    # Keep the earlier 347-module build distinct from the continuation.
    later = {"suffix72", "finish_435", "three_rows", "cycle_rows", "scaled_grid", "scaled_lift"}
    assert {mod for _, mod in files if "/" not in mod} | later == proofs
    for mod in later:
        src = (HERE / (mod + ".lean")).read_text(encoding="utf8")
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b", src)
        assert Counter(re.findall(r"^theorem (\S+)",src,re.M)) == Counter(
            re.findall(r"^#print axioms (\S+)",src,re.M))
    packed = {
        name[:-5]: s
        for s, name in (row.split() for row in (HERE / "horn-hashes.txt").read_text().splitlines())
        if name.endswith(".lean")
    }
    # These five files are generated for the mathematical audit, but have
    # not been accepted as part of this checkpoint's Lean dependency graph.
    pending = {"generated/horn72_p" + str(i) for i in range(21, 25)}
    pending.add("generated/horn72_unsat")
    listed = [mod for _, mod in files if "/" in mod]
    assert set(listed).isdisjoint(pending) and set(listed) | pending == set(packed)
    index = {}
    for line in (HERE / "horn-index.txt").read_text().splitlines():
        mod, *fields = line.split()
        sep = fields.index("|")
        assert mod not in index
        index[mod] = (fields[:sep], fields[sep + 1:])
    assert list(index) == listed
    regenerated = (HERE / ".work" / "horn" / "generated").is_dir()
    print("Generated Lean modules", len(listed),
          "checked against regenerated source" if regenerated else "index and saved log only")
    print("Outside the Lean build", sorted(pending))
    seen = set()
    used = set()
    prints = []
    # Round 3 prints all remaining auxiliary results of the first two rounds.
    delayed = Counter()
    for _, mod in files:
        name = mod.rsplit("/", 1)[-1]
        assert name not in seen
        if mod in packed and not regenerated:
            deps, names = index[mod]
            assert set(deps) <= seen
            used.update(deps)
            seen.add(name)
            prints.extend(names)
            continue
        if mod in packed:
            recorded = HERE / ".work" / "horn" / (mod + ".lean")
            data = recorded.read_bytes()
            assert sha256(data).hexdigest() == packed[mod]
            src = data.decode()
        else:
            src = (HERE / (mod + ".lean")).read_text()
        imports = {s.strip("«»") for s in re.findall(r"^(?:public )?import (\S+)", src, re.MULTILINE)}
        assert imports <= seen | {"FormalConjecturesUtil", "Mathlib.GroupTheory.FreeGroup.Reduce"}
        used.update(imports)
        seen.add(name)
        assert not re.search(
            r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b", src
        )
        named = re.findall(r"^#print axioms (\S+)", src, re.MULTILINE)
        decls = re.findall(r"^theorem (\S+)", src, re.MULTILINE)
        if mod in packed:
            assert (sorted(imports), named) == index[mod], mod
        if mod in {"partial", "round2"}:
            assert Counter(named) <= Counter(decls), mod
            delayed.update(Counter(decls) - Counter(named))
        elif mod == "round3":
            assert Counter(named) == Counter(decls) + delayed, mod
            delayed.clear()
        else:
            assert Counter(named) == Counter(decls), mod
        assert all(
            (line.startswith("theorem ") or "theorem " not in line)
            for line in src.splitlines()
            if line.strip().endswith(":= by")
        )
        prints.extend(named)
    assert not delayed and len(set(prints)) == len(prints)
    assert seen - used == {"Reduction"}
    assert {"ordered_435_of_finish", "no_71", "no_72_of_finish", "no_85",
            "horn72Prefix", "ordered_narrow_of_finish", "band_obstruction",
            "action_reduction", "free_positive_34", "expansion_34"} <= set(prints)
    log = (HERE / "lean.log").read_text().splitlines()

    def verify(lines):
        assert lines[0].startswith("Lean (version 4.36.0,")
        counts = Counter()
        for name, line in zip(prints, lines[1:], strict=True):
            if line == f"'Kourovka.«20.12».{name}' does not depend on any axioms":
                counts[()] += 1
                continue
            prefix = f"'Kourovka.«20.12».{name}' depends on axioms: ["
            assert line.startswith(prefix) and line.endswith("]")
            axioms = tuple(line[len(prefix) : -1].split(", "))
            assert axioms and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
            counts[axioms] += 1
        return counts

    totals = verify(log)
    reject(lambda: verify(log[:-1]))
    reject(lambda: verify([s.replace("propext", "sorryAx") for s in log]))
    print(
        "Original definition matched. Lean theorem count",
        len(prints),
        "axiom sets",
        sorted(totals.items()),
    )


def guards():
    scripts = sorted(HERE.glob("*.py"))
    for p in scripts:
        r = subprocess.run(
            [sys.executable, "-B", "-O", p], capture_output=True, text=True, timeout=5, check=False
        )
        assert r.returncode != 0 and r.stderr.rstrip().endswith(
            "RuntimeError: assertions required"
        ), p.name
    print("PASS", len(scripts), "Python scripts rejected -O")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeated", type=Path, help="directory with newly regenerated earlier logs")
    parser.add_argument(
        "--short", action="store_true", help="check only Lean and the six static refutations"
    )
    opt = parser.parse_args()
    guards()
    check_lean()
    short_coverage()
    if not opt.short:
        coverage(opt.repeated)
