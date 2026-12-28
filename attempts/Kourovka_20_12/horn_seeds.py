"""Build the starting clauses for cases 71 and 72 from all sixty ordered products."""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

from horn_algebra import fixed, readcase
from horn_pages import finish, header, segs
from horn_problem import Horn, canon, inv, mul
from horn_stops import shift_code, witness
from overlap_certificate import proof as axis_proof
from square_certificate import cyclic

WATCH = [(0, 1), (2, 3), (4, 6), (4, 8), (6, 8), (5, 7), (5, 9), (7, 9)]


def pair_code(a, b, r):
    w = mul(a, inv(b))
    v, _ = cyclic(w)
    assert v and r and len(v) % len(r) == 0
    n = len(v) // len(r)
    t = shift_code(w, r * n)
    assert t < 128 and n <= 32
    return t + 128 * (n - 1)


class Seeds:
    def __init__(self, z, d):
        self.z = z
        words, rows = readcase(d, d)
        self.words = words
        self.ids = {w: i for i, w in enumerate(words)}
        self.rows = rows[: next(i for i, x in enumerate(rows) if len(x) == 3)]
        self.units = {-c[0]: i for i, c in enumerate(self.rows) if len(c) == 1 and c[0] < 0}
        col = ["", "Y", "v", "Yv" if z == 71 else "Yxv", "w"]
        self.col = col
        self.slots = [mul(a, b, c) for a, b, c in product(["", "X", "u", "uX"], ["", "x", "y"], col)]
        self.centers = [
            mul(h, p)
            for p in ["X", "Xv" if z == 71 else "xv", col[1], col[3], col[4]]
            for h in ["", "u"]
        ]
        zones = [[0, 1], [2, 3], [1], [3], [4]]
        hit = self.hit = defaultdict(list)
        for t, a in enumerate(self.centers):
            for j, b in enumerate(self.slots):
                if j // 30 == t % 2 and j % 5 in zones[t // 2]:
                    continue
                r = canon(mul(b, inv(a)))
                if not r:
                    raise ValueError((t, j))
                if r in self.ids:
                    hit[t, self.ids[r]].append((j, pair_code(b, a, r)))
        assert len(self.slots) == 60
        self.start = []
        self.alts = []
        self.blocks = []
        self.hist = Counter()
        self.kinds = Counter()
        marks = Horn(z).blocks.sites
        for j in range(1, 29):
            i, p, l = marks[j - 1]
            w = mul(["", "u"][l], p, ["", "v", "w"][i])
            assert self.slots.count(w) == 1
            index = self.slots.index(w)
            self.start.append(index)
            for k in range(60):
                entry = self.cover(index, k, self.rows[j])
                self.hist[entry % 4] += 1
                self.alts.append(entry)
        for c in self.rows[29:]:
            row = self.blocker(c)
            self.kinds[row % 16] += 1
            assert row < 1 << 64
            self.blocks.append(row)

    def cover(self, i, j, cl):
        if i == j:
            return 0
        a, b = self.slots[j], self.slots[i]
        r = canon(mul(a, inv(b)))
        assert r
        if set(r.lower()) <= set("xy"):
            t = axis_proof(a, b)
            assert t is not None, (i, j, r)
            return 3 + 4 * t
        k = self.ids[r]
        t = pair_code(a, b, r)
        if k in cl:
            return 1 + (k << 2) + (t << 14)
        row = self.units[k]
        assert row < 4096
        return 2 + (k << 2) + (t << 14) + (row << 26)

    def blocker(self, cl):
        assert 1 <= len(cl) <= 2 and max(cl) < 0
        k, l = -cl[0], -cl[-1]
        if k == l:
            w = self.words[k]
            for i, j in combinations(range(5), 2):
                a, b = self.col[i], self.col[j]
                if canon(mul(a, inv(b))) == w:
                    return 8 + (k << 4) + (i << 28) + (j << 34) + (pair_code(a, b, w) << 40)
        for h, (a, b) in enumerate(WATCH):
            for p, q in [(k, l), (l, k)]:
                if self.hit[a, p] and self.hit[b, q]:
                    i, e = self.hit[a, p][0]
                    j, g = self.hit[b, q][0]
                    return h + (p << 4) + (q << 16) + (i << 28) + (j << 34) + (e << 40) + (g << 52)
        assert k == l and not set(self.words[k].lower()).intersection("vw"), (cl, self.words[k])
        _, u = witness(3, self.words[k])
        return 9 + (k << 4) + (u << 28)


def generate(z, d, path):
    b = Seeds(z, d)
    path.mkdir(exist_ok=True, parents=True)
    print(
        z,
        "negative",
        len(b.blocks),
        "by test",
        sorted(b.kinds.items()),
        "alternatives",
        sorted(b.hist.items()),
    )
    k = f"horn{z}"
    mode = "false" if z == 71 else "true"
    src = k + "_seeds"
    n = len(b.blocks)
    body = header([k + "_book", "horn_demand"], f"Initial clauses in case {z}") + "\n"
    body += fixed(k + "Base", b.blocks, 64, 300)
    body += fixed(k + "Spots", [0] + b.start, 6, 256)
    body += fixed(k + "Options", b.alts, 40, 480)
    body += f"""
noncomputable def {k}Neg (i : ℕ) := {k}Base (i-29)

noncomputable def {k}NegTest := seedLine {mode} {k}Book {k}DB {k}Neg

noncomputable def {k}CoverTest :=
  demandLine {mode} {k}Book {k}DB {k}Spots {k}Options {n}

theorem {k}Anchor : anchorTest {k}Book {k}DB = true := by decide +kernel
"""
    body += segs(k + "NegProof", k + "NegTest", [(i + 29, min(50, n - i)) for i in range(0, n, 50)])
    body += segs(k + "CoverProof", k + "CoverTest", [(i, 1) for i in range(1, 29)])
    body += f"""
theorem {k}Seeds {{G : Type*}} [Group G] [DecidableEq G] {{f : Alphabet →* G}}
    (d : ParallelGrid f {mode}) :
    ForbidRange (OffLit ({k}Book.rel f)) {k}DB 0 {n + 29} :=
  seed_sound (I := {k}Spots) (R := {k}Options) (V := {k}Neg) (n := {n})
    d {k}Anchor {k}NegProof {k}CoverProof
"""
    finish(path / (src + ".lean"), body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(71, 72))
    parser.add_argument("dest", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.case, args.dest, args.out)
