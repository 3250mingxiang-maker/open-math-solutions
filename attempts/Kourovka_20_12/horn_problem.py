"""Generate the parallel cases from their local words and four quotient families.

The SAT formula is a search aid. The Lean verification works on the clauses
used by the trimmed trace and checks each such clause in the group.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from overlap_certificate import proof as single_axis
from square_certificate import cyclic, inv, reduce_word, shifts
from verify_cycle import amenable

PAIR = [(0, 1), (0, 2), (1, 2)]
CENTERS = ["", "v", "w"]
TARGETS = ["v", "w", "wV", "u"]
B = ["", "x", "y"]
W = ["", "x", "y", "X", "Xy"]


def mul(*xs):
    return reduce_word("".join(xs))


@lru_cache(200000)
def variants(w):
    return [a for t in [w, inv(w)] for a, _ in shifts(t)]


@lru_cache(400000)
def canon(w):
    """Cyclic reduction, primitive root, least oriented cyclic shift."""
    r = cyclic(reduce_word(w))[0]
    if not r:
        return ""
    for k in range(1, len(r) // 2 + 1):
        if len(r) % k == 0 and r[:k] * (len(r) // k) == r:
            r = r[:k]
            break
    return min(variants(r))


def unify(a, b):
    return canon(a + inv(b))


def oriented(w, c):
    """Return the substitution for c from w=1 when c occurs once."""
    if w.lower().count(c) != 1:
        return None
    if c not in w:
        w = inv(w)
    a, b = w.split(c)
    return inv(b + a)


def subfa(w, c, v):
    return w.translate({ord(c): v, ord(c.upper()): inv(v)})


WW = {mul(a, inv(b)) for a, b in product(W, W)}
BB = {mul(inv(a), b) for a, b in product(B, B)}


@lru_cache(200000)
def ban(p):
    """Purely internal exclusions before any substitution."""
    if not p:
        return False
    if "u" not in p.lower():
        return single_axis(p, "") is not None
    if oriented(p, "u") in WW:
        return True
    for w in variants(p):
        if w[0].lower() != "u":
            continue
        for k in range(1, len(w) + 1, 2):
            if w[:k].lower() != "ux" * (k // 2) + "u":
                break
            if w[k:] in BB:
                return True
    return False


@lru_cache(200000)
def obvious(r):
    """Obstructions after eliminating one of the three generators."""
    if not r:
        return False
    if "u" not in r.lower() and ban(r):
        return True
    syms = set(r.lower())
    if len(syms) == 1:
        return True
    assert len(syms) == 2
    if any(r.lower().count(c) == 1 for c in syms):
        return True
    if len(r) > 12:
        return False
    code = {a: i for i, a in enumerate(sorted(syms), 1)}
    return bool(amenable(tuple(code[c.lower()] * (1 if c.islower() else -1) for c in r)))


def quotient(s, t):
    return {mul(inv(b), a) for a, b in product(s, t)}


class Blocks:
    """Slots, necessary covers, forbidden horizontal contacts and boundary slots."""

    def __init__(self, z):
        assert z in [71, 72]
        self.z = z
        cols = self.cols = [["", "Y"], ["", "Y" if z == 71 else "Yx"], [""]]
        local = self.local = [
            Counter(mul(r, b, c) for r, b, c in product(["", "X"], B, part)) for part in cols
        ]
        sites = self.sites = [
            (i, p, h) for i in range(3) for p in local[i] if local[i][p] == 1 for h in range(2)
        ]
        assert len(sites) == 28
        pins = self.pins = [(0, "X"), (1, "X" if z == 71 else "x")]
        heads = self.heads = [(i, cols[i][-1]) for i in range(3)]
        self.bis = []
        for i, j in PAIR:
            bad = quotient(cols[i], cols[j]) | quotient([pins[i][1]], local[j])
            if j < 2:
                bad |= quotient(local[i], [pins[j][1]])
            self.bis.append(bad)
        self.bis.append(WW)
        edges = self.edges = defaultdict(list)
        weak = self.weak = defaultdict(set)
        hits = defaultdict(set)
        for i, j in PAIR + [(k, k) for k in range(3)]:
            k = PAIR.index((i, j)) if i != j else 3
            for p, h, q, l in product(local[i], range(2), local[j], range(2)):
                if i == j:
                    if (h, l) != (1, 0):
                        continue
                    w = mul(q, inv(p))
                else:
                    w = mul(inv(q), ["", "u", "U"][h - l], p)
                if w in self.bis[k]:
                    continue
                key = (k, w)
                left = (i, p, h)
                right = (j, q, l)
                edges[key].append((left, right))
                for a in [left, right]:
                    if a in sites:
                        hits[key].add(a)
                    if a[:2] in heads + pins:
                        weak[key].add(a)
        self.keys = sorted(hits)
        self.covers = [[key for key in self.keys if s in hits[key]] for s in sites]

    def conflict(self, touched):
        return any(sum((*p, h) in touched for p in self.heads) > 1 for h in range(2)) or any(
            all((*p, h) in touched for h in range(2)) for p in self.pins
        )


def dimacs(row):
    return " ".join(map(str, row)) + " 0\n"


class Horn:
    """Atoms are the relators in the contact, transitivity and parallel-pair lists."""

    def __init__(self, z):
        self.z = z
        self.rows = {}
        self.atoms = {}
        self.inside = {}
        d = self.blocks = Blocks(z)
        self.add(self.var(""))
        ids = self.ids = {(k, w): self.eq(w, TARGETS[k]) for k, w in d.keys}
        for cover in d.covers:
            self.add(*(ids[key] for key in cover))
        for k, ps in enumerate(d.bis):
            for w in sorted(ps):
                self.add(-self.eq(w, TARGETS[k]))
        for s, t in combinations(d.keys, 2):
            if d.conflict(d.weak[s] | d.weak[t]):
                self.add(-ids[s], -ids[t])
        for s in d.keys:
            if d.conflict(d.weak[s]):
                self.add(-ids[s])
        slots = list(
            dict.fromkeys(
                mul(h, w, CENTERS[i]) for i, g in enumerate(d.local) for h in ["", "u"] for w in g
            )
        )
        assert len(slots) == 42
        for p, q, t in combinations(slots, 3):
            self.triangle(self.eq(p, q), self.eq(p, t), self.eq(t, q))
        for k in range(3):
            keys = [w for a, w in d.keys if a == k]
            for w, t in combinations(keys, 2):
                self.triangle(self.eq(w, TARGETS[k]), self.eq(t, TARGETS[k]), self.eq(w, t))
        self.units = set()
        for p, i in self.inside.items():
            if ban(p):
                self.add(-i)
                self.units.add(p)

    def var(self, p):
        if p not in self.atoms:
            i = len(self.atoms) + 1
            self.atoms[p] = i
            if not set(p.lower()).intersection("vw"):
                self.inside[p] = i
        return self.atoms[p]

    def eq(self, p, q):
        return self.var(unify(p, q))

    def add(self, *lits):
        row = tuple(sorted(set(lits) - {-1}))
        if 1 in row and self.rows:
            return
        assert row
        if any(-t in row for t in row):
            return
        self.rows[row] = None

    def triangle(self, a, b, c):
        self.add(-a, -b, c)
        self.add(-a, -c, b)
        self.add(-b, -c, a)

    def pivots(self):
        keys = [k for k in self.inside if k and k not in self.units]
        for p in keys:
            letters = [c for c in "uyx" if p.lower().count(c) == 1]
            if not letters:
                continue
            c = letters[0]
            i = self.inside[p]
            g = oriented(p, c)
            hi = {"": 1}
            for q in keys:
                if p == q:
                    continue
                j = self.inside[q]
                r = q if c not in q.lower() else canon(subfa(q, c, g))
                if obvious(r):
                    self.add(-i, -j)
                    continue
                if r not in hi:
                    hi[r] = self.inside.get(r, j)
                k = hi[r]
                if k != j:
                    self.add(-i, -j, k)
                    self.add(-i, -k, j)

    def overlaps(self, n=8):
        entries = defaultdict(set)
        for r, i in self.inside.items():
            if r in self.units:
                continue
            for t in sorted(set(variants(r))):
                for j in range(min(2, len(t)), len(t) + 1):
                    b, a = t[:j], t[j:]
                    if len(a) > n:
                        continue
                    # The extra clauses will be written in lexicographic order.
                    for f, l in entries[b]:
                        if l == i or len(f) + len(a) > n:
                            continue
                        if a and f and (a[0] == f[0] or a[-1] == f[-1]):
                            continue
                        v = unify(a, f)
                        if v in self.inside:
                            self.triangle(l, i, self.inside[v])
                        elif ban(v):
                            self.add(-l, -i)
                    entries[b].add((a, i))

    def save(self, d):
        d.mkdir(exist_ok=True, parents=True)
        (d / "atoms.txt").write_text("".join(f"{i} {r}\n" for r, i in self.atoms.items()))
        self.pivots()
        prefix = len(self.rows)
        self.overlaps()
        with (d / "formula.cnf").open("w") as f:
            print("p cnf", len(self.atoms), len(self.rows), file=f)
            it = iter(self.rows)
            for _ in range(prefix):
                f.write(dimacs(next(it)))
            f.writelines(sorted(map(dimacs, it)))
        print(
            self.z,
            "words",
            len(self.atoms),
            "contact candidates",
            len(self.ids),
            "initial",
            prefix,
            "total",
            len(self.rows),
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(71, 72))
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    Horn(args.case).save(args.dest)
