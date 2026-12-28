"""Small group-algebra witnesses for the used input clauses of cases 71 and 72."""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path

from horn_pages import blocks, fields, finish, header, paged, segs
from horn_problem import Horn, ban, canon, inv, obvious, oriented, subfa, unify
from square_certificate import cyclic, reduce_word

LETTERS = "xXyYuUvVwW"


def tape(w):
    assert len(w) < 64
    return len(w) + (fields([LETTERS.index(c) for c in w], 4) << 6)


def readcase(d, atoms):
    with (atoms / "atoms.txt").open() as f:
        words = [""]
        for row in f:
            i, w = row.rstrip("\n").split(" ", 1)
            assert int(i) == len(words) and canon(w) == w
            words.append(w)
    with (d / "use.cnf").open() as f:
        p, cnf, n, m = next(f).split()
        assert (p, cnf) == ("p", "cnf") and int(n) + 1 == len(words)
        rows = [(1,)]
        for line in f:
            r = tuple(map(int, line.split()))
            assert not r[-1] and tuple(sorted(set(r[:-1]))) == r[:-1]
            rows.append(r[:-1])
        assert len(rows) == int(m) + 1
    return words, rows


@lru_cache(20000)
def shifted(w):
    if not w:
        return {"": 0}
    assert len(w) <= 32
    return {a[k:] + a[:k]: 2 * k + b for b, a in enumerate((w, inv(w))) for k in range(len(a))}


@lru_cache(20000)
def powered(w, k):
    assert 1 <= k <= 32
    return {t * k: code + 64 * (k - 1) for t, code in shifted(w).items()}


def tri(s, t, r, h, j):
    assert max(s, t, r) < 2048 and h < 64 and j < 64
    return s + (t << 11) + (r << 22) + (h << 33) + (j << 39)


def triangle(a, b, c, na=1, nb=1, nc=1):
    """Split a and b into inverse prefixes and tails. The tails must spell c."""
    r = len(a) * na + len(b) * nb - len(c) * nc
    if r < 0 or r % 2:
        return None
    k = r // 2
    if k > min(len(a) * na, len(b) * nb):
        return None
    for s, i in powered(a, na).items():
        prefix = inv(s[:k])
        for t, j in powered(b, nb).items():
            if not t.startswith(prefix):
                continue
            h = powered(c, nc).get(t[k:] + s[k:])
            if h is not None:
                return tri(i, j, h, k, 0)
    return None


@lru_cache(100000)
def substitutions(p, q):
    return [(c, canon(subfa(q, c, oriented(p, c)))) for c in "uyxvw" if p.lower().count(c) == 1]


def positive_pivot(a, b, c):
    for flip, (p, q) in enumerate(((a, b), (b, a))):
        for (z, r), (z2, t) in zip(substitutions(p, q), substitutions(p, c), strict=True):
            if r == t:
                assert z == z2
                return flip, z, r
    return None


def double_pivot(a, b):
    for flip, (p, q) in enumerate(((a, b), (b, a))):
        for z, r in substitutions(p, q):
            if obvious(r):
                return flip, z, r


def triangle_extra(a, b, c):
    for k in (2, 3, 4):
        for e in [(1, 1, k), (k, 1, 1), (1, k, 1)]:
            w = triangle(a, b, c, *e)
            if w is not None:
                return w
    for s, i in shifted(a).items():
        for t, j in shifted(b).items():
            for h in range(min(len(s), len(t)), -1, -1):
                if inv(s[:h]) != t[:h]:
                    continue
                core, r = cyclic(t[h:] + s[h:])
                if not c or not core or len(core) % len(c):
                    continue
                k = powered(c, len(core) // len(c)).get(core)
                if k is not None:
                    return tri(i, j, k, h, r)


def negative_tri(a, b):
    for s, i in shifted(a).items():
        for t, j in shifted(b).items():
            for h in range(min(len(s), len(t)), -1, -1):
                if inv(s[:h]) != t[:h]:
                    continue
                raw = t[h:] + s[h:]
                if raw != reduce_word(raw):
                    continue
                core, r = cyclic(raw)
                if not core:
                    continue
                w = canon(core)
                if ban(w):
                    k = powered(w, len(core) // len(w))[core]
                    return w, tri(i, j, k, h, r)


def pin_clauses(d):
    """Only these clauses need the marked-slot exclusion rule."""
    forced = {}
    keys = d.blocks.keys
    for l, a in enumerate(keys):
        for b in keys[l:]:
            if d.blocks.conflict(d.blocks.weak[a] | d.blocks.weak[b]):
                ids = tuple(sorted({-d.ids[a], -d.ids[b]}))
                forced[ids] = a, b
    return forced


def group(z, words, rows):
    h = Horn(z)
    assert words == ["", *h.atoms]
    pin = pin_clauses(h)
    horizontal = {
        (-h.atoms[unify(x, w)],): (k, x)
        for k, w in enumerate(["v", "w", "wV", "u"])
        for x in h.blocks.bis[k]
    }
    for cl in rows:
        if cl == (1,):
            yield "truth", 0
            continue
        if len(cl) > 3:
            yield "demand", cl
            continue
        if cl in pin:
            yield "pin", pin[cl]
            continue
        if cl in horizontal and horizontal[cl][0] != 3:
            yield "blocked", horizontal[cl]
            continue
        w = [words[abs(i)] for i in cl]
        assert cl[0] < 0
        if len(cl) == 1:
            if not ban(w[0]):
                yield "unknown", (cl, w)
            else:
                yield "ban", w[0]
            continue
        if len(cl) == 2 and cl[1] < 0:
            r = double_pivot(*w)
            if r is not None:
                yield "two", r
                continue
            r = negative_tri(*w)
            if r is not None:
                yield "neg", r
            else:
                yield "unknown", (cl, w)
            continue
        assert cl[-1] > 0
        a, b, c = (w[0], w[0], w[1]) if len(cl) == 2 else w
        r = triangle(a, b, c)
        if r is not None:
            yield "tri", r
            continue
        r = positive_pivot(a, b, c)
        if r is not None:
            yield "pivot", r
            continue
        r = triangle_extra(a, b, c)
        if r is not None:
            yield "extra", r
        else:
            yield "unknown", (cl, w)


def denotes(w, r):
    v, k = cyclic(reduce_word(w))
    assert k < 64
    if not r:
        assert not v
        return k << 11
    assert v and len(v) % len(r) == 0
    return powered(r, len(v) // len(r))[v] + (k << 11)


def cert(tag, i, j, k, q):
    assert tag < 4 and max(i, j, k) < 4096 and q < 1 << 54
    return tag + (i << 2) + (j << 14) + (k << 26) + (q << 38)


def pivot_code(p, z):
    t = p if z in p else inv(p)
    i = t.index(z)
    assert i < 32
    return 2 * i + (z not in p)


def algebra_witnesses(z, words, rows):
    roots = {}
    stops = {}

    def stop(w, scope=3):
        return stops.setdefault((scope, w), len(stops))

    allrules = Counter()
    start = next(i for i, x in enumerate(rows) if len(x) == 3)
    proof = []
    for idx, (kind, payload) in enumerate(group(z, words, rows)):
        cl = rows[idx]
        if idx < start:
            assert kind in {"truth", "demand", "blocked", "ban", "pin"}
            continue
        assert kind not in {"truth", "demand", "blocked", "pin", "unknown"}, (kind, payload)
        allrules[kind] += 1
        if kind in ("tri", "extra"):
            proof.append(cert(0, -cl[0], -cl[-2], cl[-1], payload))
        elif kind == "neg":
            w, t = payload
            proof.append(cert(3, -cl[0], -cl[1], stop(w), t))
        elif kind == "ban":
            proof.append(cert(3, -cl[0], -cl[0], stop(payload), tri(0, 0, 64, 0, 0)))
        else:
            assert kind in ("pivot", "two")
            flip, c, r = payload
            i, j = (-cl[0], -cl[-2]) if kind == "pivot" else (-cl[0], -cl[1])
            if flip:
                i, j = j, i
            p, q = words[i], words[j]
            u = oriented(p, c)
            t = pivot_code(p, c) + (denotes(subfa(q, c, u), r) << 6)
            if kind == "pivot":
                j3 = cl[-1]
                t += denotes(subfa(words[j3], c, u), r) << 23
                key = roots.setdefault(r, len(roots))
                assert key < 16384
                proof.append(cert(1, i, j, j3, key + (t << 14)))
            else:
                scope = 3 if ban(r) else "xyu".index(c)
                if scope != 3:
                    assert not set(u.lower()) - (set("xyu") - {c})
                    assert set(r.lower()) <= set("xyu") - {c}
                proof.append(cert(2, i, j, stop(r, scope), t))
    assert len(proof) == len(rows) - start
    print(
        z,
        "first algebra",
        start,
        "checks",
        len(proof),
        "roots",
        len(roots),
        "exclusions",
        len(stops),
        dict(allrules),
        flush=True,
    )
    return list(roots), list(stops), start, proof


def fixed(name, vs, width, stride, asword=False):
    page = name + "Page"
    read = f"{page}.readNat {stride} {width} {(1 << width) - 1} i"
    if asword:
        read = "Tape.read (" + read + ")"
    return paged(page, blocks(vs, width, stride)) + f"\nnoncomputable def {name} (i : ℕ) := {read}\n"


def book(z, path, words, roots, stops):
    key = f"horn{z}"
    name = key + "_book"
    body = header([key + "_db", "horn_clauses"], f"Case {z} relators and auxiliary roots") + "\n"
    body += fixed(key + "Term", [tape(w) for w in words], 56, 320, True)
    body += fixed(key + "Root", [tape(w) for w in roots], 128, 144, True)
    body += fixed(key + "Stop", [tape(w) for s, w in stops], 72, 256, True)
    body += fixed(key + "Scope", [s for s, w in stops], 2, 4096)
    body += f"""
noncomputable def {key}Book : WordBook :=
  ⟨{key}Term,{key}Root,{key}Stop,{key}Scope,{len(stops)}⟩
"""
    finish(path / (name + ".lean"), body)
    return name


def clause_module(z, src, first, proof, num, path, perseg):
    key = f"horn{z}A{num}"
    name = f"horn{z}_a{num}"
    b = f"horn{z}Book"
    m = f"horn{z}DB"
    body = header([src], f"Case {z} inputs {first} through {first + len(proof) - 1}") + "\n"
    body += fixed(key + "Data", proof, 92, 200)
    body += f"""
noncomputable def {key}Reasons (i : ℕ) := {key}Data (Nat.sub i {first})

noncomputable def {key}Test : ℕ → Bool := {b}.line {m} {key}Reasons
"""
    parts = [(first + j, min(perseg, len(proof) - j)) for j in range(0, len(proof), perseg)]
    body += segs(key + "Check", key + "Test", parts)
    body += f"""
theorem {key}Sound {{G : Type*}} [Group G] {{f : Alphabet →* G}} (h : HasUniqueNProd 2 G)
    (ok : {b}.valid f) :
    ForbidRange (OffLit ({b}.rel f)) {m} {first} {len(proof)} :=
  WordBook.sound (V := {key}Reasons) h ok {key}Check
"""
    finish(path / (name + ".lean"), body)
    return name, key + "Sound"


def generate(z, d, atoms, path, perseg=500, perfile=20000):
    path.mkdir(exist_ok=True, parents=True)
    words, rows = readcase(d, atoms)
    roots, stops, start, proof = algebra_witnesses(z, words, rows)
    (d / "stops.txt").write_text("".join(f"{i} {s} {w}\n" for i, (s, w) in enumerate(stops)))
    src = book(z, path, words, roots, stops)
    deps = []
    body = ""
    for k, j in enumerate(range(0, len(proof), perfile)):
        name, thm = clause_module(z, src, start + j, proof[j : j + perfile], k, path, perseg)
        body += f"  have h{k + 1} := h{k}.chain ({thm} h ok)\n"
        deps.append(name)
    last = f"horn{z}_algebra"
    body = (
        header(deps, f"Algebraic inputs of case {z}")
        + f"""
theorem horn{z}Algebra {{G : Type*}} [Group G] {{f : Alphabet →* G}} (h : HasUniqueNProd 2 G)
    (ok : horn{z}Book.valid f)
    (h0 : ForbidRange (OffLit (horn{z}Book.rel f)) horn{z}DB 0 {start}) :
    ForbidRange (OffLit (horn{z}Book.rel f)) horn{z}DB 0 {len(rows)} := by
"""
        + body
        + f"  exact h{len(deps)}\n"
    )
    finish(path / (last + ".lean"), body)
    (path / f"horn{z}_algebra.list").write_text("\n".join([src, *deps, last]) + "\n")
    print(z, "algebra modules", len(deps), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(71, 72))
    parser.add_argument("dest", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.case, args.dest, args.dest, args.out)
