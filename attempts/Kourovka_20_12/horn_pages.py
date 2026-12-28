"""Generate Lean modules for a positive LRAT trace.

The data pages are ordinary natural numbers. Each index and each propagation
is checked by the kernel via rup_rules and rup_store, including strict decrease
of the line number. Renumbering and packing are outside the trusted base.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import itertools
import re
from pathlib import Path


def header(deps, title):
    imports = "\n".join("public import " + s for s in deps)
    return f"""/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
{imports}

/-!
# Kourovka 20.12. {title}
-/

@[expose] public section
namespace Kourovka.«20.12»
"""


def finish(path, text):
    names = re.findall(r"^theorem (\S+)", text, re.MULTILINE)
    audit = "\n".join("#print axioms " + s for s in names)
    path.write_text(text + "\n" + audit + "\n\nend Kourovka.«20.12»\n")


def fields(xs, w):
    r = 0
    for x in reversed(xs):
        assert 0 <= x < 1 << w
        r = (r << w) | x
    return r


def stream(xs, w, stride):
    """A variable-size entry has a 26-bit starting address and a length."""
    pages = []
    pointers = []
    used = 0
    for code, size in xs:
        assert 0 <= code < 1 << (w * size)
        if not pages or used + size > stride:
            used = 0
            pages.append(0)
        pos = (len(pages) - 1) * stride + used
        assert pos < 1 << 26
        pointers.append((size << 26) | pos)
        pages[-1] |= code << (used * w)
        used += size
    return pages, pointers


def blocks(xs, w, stride):
    return [fields(xs[i : i + stride], w) for i in range(0, len(xs), stride)]


def paged(name, words, cap=128):
    """Low bits select a subtree, high bits select a page within the subtree."""
    out = []
    assert words

    def merge(values):
        if len(values) == 1:
            return str(values[0])
        return "(.join " + merge(values[::2]) + "\n    " + merge(values[1::2]) + ")"

    def decl(k, s):
        out.append(f"noncomputable def {k} : Pages :=\n  {s}\n")

    n = 1
    while len(words) > cap * n:
        n *= 2
    names = []
    for j in range(n):
        key = f"{name}Part{j}" if n != 1 else name
        names.append(key)
        decl(key, merge([f"(.data {hex(v)})" for v in words[j::n]]))
    if n > 1:
        decl(name, merge(names))
    return "\n".join(out)


def segs(name, test, parts):
    """Only the leaf facts use evaluation. Join adjacent intervals by segment_add."""
    assert parts and all(n > 0 for i, n in parts)
    assert all(a + s == b for (a, s), (b, _) in itertools.pairwise(parts))
    first = parts[0][0]
    count = sum(n for _, n in parts)

    def tree(i, j):
        if i + 1 == j:
            return f"{name}_{i}"
        k = (i + j) // 2
        return f"(segment_add {tree(i, k)} {tree(k, j)})"

    body = "".join(
        f"""
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 40000 in
theorem {name}_{k} : segment {test} {i} {n} = true := by
  decide +kernel
"""
        for k, (i, n) in enumerate(parts)
    )
    return (
        body
        + f"""
attribute [local irreducible] segment in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem {name} : segment {test} {first} {count} = true :=
  {tree(0, len(parts))}
"""
    )


def lit(i):
    assert i and abs(i) < 4096
    return (abs(i) << 1) + (i < 0)


def trace_files(d):
    # Row zero is an extra true unit at the empty word, never referenced.
    clauses = [(1,)]
    with (d / "use.cnf").open() as f:
        p, cnf, n, m = next(f).split()
        assert (p, cnf) == ("p", "cnf") and int(n) < 4096
        for row in f:
            xs = tuple(map(int, row.split()))
            assert len(xs) > 1 and xs[-1] == 0
            clauses.append(xs[:-1])
        assert len(clauses) == int(m) + 1
    assert all(min(s) > 0 and len(s) > 3 for s in clauses[1:29])
    assert all(len(s) <= 3 for s in clauses[29:])
    first = len(clauses)
    hints = []
    with (d / "use.lrat").open() as f:
        for row in f:
            data = list(map(int, row.split()))
            stop = data.index(0)
            assert data[0] == len(clauses) < 1 << 20 and not data[-1]
            current = tuple(data[1:stop])
            off = set(current)
            proof = []
            for j in data[stop + 1 : -1]:
                assert 0 < j < data[0]
                delta = set(clauses[j]) - off
                if not delta:
                    proof.append(j)
                    break
                assert len(delta) == 1
                t = next(iter(delta))
                assert -t not in off
                off.add(-t)
                proof.append(j | (lit(t) << 20))
            else:
                raise ValueError("missing conflict")
            assert len(proof) < 1 << 14
            hints.append((fields(proof, 33), len(proof)))
            clauses.append(current)
    assert hints and not clauses[-1]
    return clauses, first, hints


def tables(z, clauses, path):
    small = []
    extra = []
    for row in clauses:
        val = fields(list(map(lit, row)), 13)
        if len(row) > 3:
            extra.append((val, len(row)))
            small.append(None)
        else:
            small.append(val)
    data, where = stream(extra, 13, 2048)
    assert max(where) < 1 << 39
    it = iter(where)
    packed = [n if n is not None else (1 << 39) + next(it) for n in small]
    name = f"horn{z}_db"
    m = f"horn{z}"
    body = header(["rup_store"], f"Clauses of the parallel proof for case {z}") + "\n"
    body += paged(m + "Short", blocks(packed, 40, 512)) + "\n" + paged(m + "Long", data)
    body += f"""
noncomputable def {m}Raw (i : ℕ) := {m}Short.readNat 512 40 1099511627775 i

noncomputable def {m}DB : ℕ → ℕ := clauseTable {m}Short {m}Long

theorem {m}Last : {m}DB {len(clauses) - 1} = 0 := by decide +kernel
"""
    finish(path / (name + ".lean"), body)
    return name


def slices(lengths, limit):
    first = 0
    acc = 0
    for i, size in enumerate(lengths):
        if acc and acc + size > limit:
            yield first, i - first
            first = i
            acc = 0
        acc += size
    if acc:
        yield first, len(lengths) - first


def proof_module(z, src, first, hints, key, path, perseg):
    r = f"horn{z}P{key}"
    name = f"horn{z}_p{key}"
    parts = [(first + j, n) for j, n in slices([t[1] for t in hints], perseg)]
    data, where = stream(hints, 33, 512)
    body = (
        header([src], f"Propagation in case {z}, lines {first} through {first + len(hints) - 1}")
        + "\n"
    )
    body += paged(r + "Range", blocks(where, 40, 512)) + "\n" + paged(r + "Trace", data)
    bound = max(s for _, s in hints)
    body += f"""
noncomputable def {r}Test : ℕ → Bool :=
  rupLine horn{z}DB (stepTable {r}Range {r}Trace {first}) {bound}
"""
    body += segs(r + "Check", r + "Test", parts)
    body += f"""
theorem {r}Extend {{P : ℕ → Prop}} (h : ForbidRange (OffLit P) horn{z}DB 0 {first}) :
    ForbidRange (OffLit P) horn{z}DB 0 {first + len(hints)} :=
  rup_range (n := {len(hints)}) (data := stepTable {r}Range {r}Trace {first}) (limit := {bound})
    h {r}Check
"""
    finish(path / (name + ".lean"), body)
    return name, r + "Extend"


def generate(z, d, path, perseg=20000, perfile=400000):
    path.mkdir(exist_ok=True, parents=True)
    clauses, first, hints = trace_files(d)
    print(z, "first", first, "rows", len(hints), "hints", sum(n for _, n in hints), flush=True)
    src = tables(z, clauses, path)
    print("database", src, flush=True)
    deps = []
    body = ""
    for k, (q, n) in enumerate(slices([t[1] for t in hints], perfile)):
        name, thm = proof_module(z, src, first + q, hints[q : q + n], k, path, perseg)
        body += f"  have h{k + 1} := {thm} h{k}\n"
        deps.append(name)
    last = f"horn{z}_unsat"
    body = (
        header(deps, f"Parallel propagation contradiction for case {z}")
        + f"""
theorem horn{z}Unsat {{P : ℕ → Prop}} (h0 : ForbidRange (OffLit P) horn{z}DB 0 {first}) :
    False := by
"""
        + body
        + f"  exact rup_end h{len(deps)} (by decide) horn{z}Last\n"
    )
    finish(path / (last + ".lean"), body)
    (path / f"horn{z}_trace.list").write_text("\n".join([src, *deps, last]) + "\n")
    print(z, "propagation modules", len(deps), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(71, 72))
    parser.add_argument("dest", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.case, args.dest, args.out)
