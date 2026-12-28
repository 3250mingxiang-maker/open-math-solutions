"""Independent clause checker for the anchored encoding, including the 84 old CNFs.

Start from the 441 ordered choices of two outer markings, not a solver's
variable dictionary. Interpret each fresh variable in order. Early stopping
is allowed at specific boundaries of the structural checks. Every subsequent
row must prove a group implication, even if its literals never occur in the
proof of UNSAT. See Sections 12, 14 and 19.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path

# Encode signed letters -5,...,-1,1,...,5 by ASCII a,...,e,g,...,k.
# Byte order agrees with generator order. Reflection in 'f' gives inverses.
F = ord("f")
symbols = [bytes([x]) for x in range(F - 5, F + 6)]
flip = bytes.maketrans(b"abcdefghijk", b"kjihgfedcba")
erase = tuple(c + c.translate(flip) for c in symbols if c != b"f")


def inv(w):
    return w[::-1].translate(flip)


def clean(w):
    while any(pattern in w for pattern in erase):
        for pattern in erase:
            w = w.replace(pattern, b"")
    return w


def conjugates(w):
    for word in (w, inv(w)):
        for i in range(len(word)):
            yield word[i:] + word[:i]


@lru_cache(maxsize=120000)
def relator(w):
    v = clean(w)
    while v and v[0] + v[-1] == 2 * F:
        v = v[1:-1]
    if not v:
        return b""
    # First positive rotation that fixes v gives its least period.
    return min(conjugates(v[: (v + v).find(v, 1)]))


@lru_cache(maxsize=10000)
def pivot(w):
    twice = w + inv(w)
    for i, x in enumerate(w):
        if twice.count(x) == 1:
            rest = w[i + 1 :] + w[:i]
            return bytes([x]), inv(rest)
    return None


@lru_cache(maxsize=150000)
def image(p, w):
    a, z = pivot(p)
    assert a not in z and inv(a) not in z
    return relator(w.replace(a, z).replace(inv(a), inv(z)))


def deduce(hyps, goal):
    """Some order of one-letter substitutions proves goal=1."""
    if not goal or goal in hyps:
        return True
    for p in hyps:
        if pivot(p) and deduce([image(p, h) for h in hyps if h != p], image(p, goal)):
            return True
    return False


def consequence(facts, goal):
    # Tails of two cyclic conjugates with a common beginning have
    # equal values. Cache all such prefixes to avoid pair enumeration.
    entries = defaultdict(set)
    available = set()
    todo = set(facts)
    for depth in range(10):
        if not todo or len(available) > 400:
            return False
        chosen = sorted(todo, key=lambda w: (len(w), w))[:80]
        more = set()
        for w in chosen:
            for rot in conjugates(w):
                for j in range(1 if len(w) <= 5 else (2 if len(w) <= 7 else 3), len(w) + 1):
                    beg, tail = rot[:j], rot[j:]
                    old = entries[beg]
                    if tail not in old:
                        for partner in old:
                            if len(tail) + len(partner) > 10:
                                continue
                            if (
                                partner
                                and tail
                                and (tail[0] == partner[0] or tail[-1] == partner[-1])
                            ):
                                continue
                            z = relator(tail + inv(partner))
                            if z == goal:
                                return True
                            if z:
                                more.add(z)
                        old.add(tail)
        available.update(chosen)
        todo |= more
        todo -= available
    return False


def representatives():
    pairs = list(permutations(range(3), 2))
    meeting = {(0, e, f) for e, f in product(pairs, repeat=2) if e < f}
    separated = {
        (1, e, f) for e, f in product(pairs, repeat=2) if e <= f and e[0] < e[1] and f[0] < f[1]
    }
    anchors = meeting | separated

    def rename(t, p):
        kind, *edges = t
        changed = [(p[i], p[j]) for i, j in edges]
        if kind:
            changed = [tuple(sorted(e)) for e in changed]
        return kind, *sorted(changed)

    orbit = Counter(
        min((rename(a, p), rename(b, p)) for p in permutations(range(3)))
        for a, b in product(anchors, repeat=2)
    )
    assert len(orbit) == 86 and sum(orbit.values()) == 441
    return sorted(orbit)


def factors(left, right, size=(4, 3, 5)):
    a, m, c = size
    assert a + m + c == 12 and min(size) >= 3
    middle = [b""] + symbols[6:5 + m]

    def build(a, n, b, roots):
        separate, first, second = a
        roots = iter(roots)
        rows = [b"", b[first[0]] + inv(b[first[1]])]
        if separate:
            rows.append(next(roots))
        rows.append(rows[2 * separate] + b[second[0]] + inv(b[second[1]]))
        rows.extend(roots)
        assert len(rows) == n
        return rows

    spare = symbols[5 + m:]
    A = build(left, a, middle, spare[:a - 3])
    C = [inv(w) for w in build(right, c, list(map(inv, middle)), spare[a - 3:])]
    return A, middle, C


class Earlier:
    separate_axes = True

    def grid(self, left, right, size):
        return factors(left, right, size)

    def additional_marks(self):
        return None

    def extra_step(self, facts, goal):
        return False

    def __init__(self, lines):
        self.lines = iter(lines)
        p, f, n, m = next(self.lines).split()
        assert (p, f) == ("p", "cnf")
        self.n, self.m = int(n), int(m)
        self.count = self.top = 0
        self.index = {}
        self.words = {}

    def row(self):
        self.count += 1
        *row, z = map(int, next(self.lines).split())
        assert z == 0 and self.count <= self.m and all(0 < abs(i) <= self.n for i in row)
        return row

    def expect(self, *lits):
        got = self.row()
        if sorted(lits) != sorted(got):
            raise ValueError(("structural clause", self.count, got, "expected", lits))

    def fresh(self):
        self.top += 1
        assert self.top <= self.n
        return self.top

    def equal(self, x, y):
        word = relator(inv(y) + x)
        if word not in self.index:
            idx = self.fresh()
            self.index[word] = idx
            self.words[idx] = word
        return self.index[word]

    def some(self, tests, equivalence=False):
        # When the implication is one-sided any actual witness is allowed.
        marker = self.fresh()
        self.expect(-marker, *tests)
        if equivalence:
            for t in tests:
                self.expect(-t, marker)
        return marker

    def at_least_two(self, hits):
        self.expect(*hits)
        for t in hits:
            self.expect(*(s for s in hits if s != t))

    @staticmethod
    def supports(anchor):
        disjoint, (a, b), (c, d) = anchor
        return [(0, a, 1, b), (2 * disjoint, c, 2 + disjoint, d)]

    def marked(self, anchor, side):
        left, mid, right = self.forward if side == 0 else self.backward
        edges = self.supports(anchor)
        for (i, a, j, b), (h, _, l, _) in (edges, edges[::-1]):
            output = clean(left[i] + mid[a])
            assert output == clean(left[j] + mid[b])
            # Exclude any lift over an exclusive vertex of the other edge.
            for row in sorted({h, l} - {i, j}):
                for z in mid:
                    self.expect(-self.equal(output, left[row] + z))
            positions = []
            for k, r in enumerate(right):
                marker = self.fresh()
                positions.append(marker)
                for cell in self.cells:
                    if cell[2 - side] != k:
                        x = self.values[cell]
                        self.expect(-marker, -self.equal(inv(x) if side else x, output + r))
            self.expect(*positions)

    def axes(self, anchor, side, triangle):
        L, M, R = self.forward if side == 0 else self.backward

        def axis(w):
            x = clean(w)
            return min(x, inv(x))

        if len(L) <= 4 and (len(L) < 4 or self.separate_axes):
            s, t = [axis(L[i] + inv(L[j])) for i, a, j, b in self.supports(anchor)]
            for z in (t, inv(t)):
                self.expect(-self.equal(s, z))
            if self.m == self.count:
                return

        # Unique after grouping. Opposite-cell comparisons are listed once
        # per freely distinct output, in original (not reversed) cell order.
        unique = {}
        for cell in self.cells:
            x = self.values[cell]
            if x in unique:
                continue
            bit = self.fresh()
            unique[x] = bit
            same = sorted(
                {self.equal(x, y) for t, y in self.values.items() if t[2 - side] != cell[2 - side]}
            )
            for clash in same:
                self.expect(-bit, -clash)
            self.expect(bit, *same)

        incidence = defaultdict(list)
        avoided = [defaultdict(list) for _ in L]
        third_edge = []
        for (i, j), (a, b), k in product(
            combinations(range(len(L)), 2), permutations(range(len(M)), 2), range(len(R))
        ):
            value = L[i] + M[a]
            eq = self.equal(value, L[j] + M[b])
            cell = (k, a, i) if side else (i, a, k)
            ok = unique[self.values[cell]]
            witness = self.fresh()
            self.expect(-witness, eq)
            self.expect(-witness, ok)
            self.expect(witness, -ok, -eq)
            # These two differences come from crossing the two lifts.
            s = axis(L[j] + inv(L[i]))
            t = axis(inv(M[b] + R[k]) + M[a] + R[k])
            incidence[s, t].append(witness)
            if (i, j) == (1, 2):
                third_edge.append(witness)
            for z, row in enumerate(L):
                if z in (i, j):
                    continue
                test = self.fresh()
                self.expect(-test, witness)
                for d in M:
                    self.expect(-test, -self.equal(value, row + d))
                avoided[z][t].append(test)
        if triangle:
            self.expect(*third_edge)
        for available in avoided:
            self.at_least_two([self.some(tests) for tests in available.values()])
        if self.m == self.count:
            return
        alive = {pair: self.some(flags, True) for pair, flags in incidence.items()}
        for missing in sorted({s for s, t in alive}):
            choices = []
            for other in sorted({t for s, t in alive if s != missing}):
                flags = [bit for (s, t), bit in alive.items() if s != missing and t == other]
                choices.append(self.some(flags, True))
            self.at_least_two(choices)

    def structural(self, left, right, size=(4, 3, 5), edges=()):
        A, B, C = self.forward = self.grid(left, right, size)
        self.backward = tuple(list(map(inv, S)) for S in [C, B, A])
        self.cells = list(product(*map(range, size)))
        self.values = {t: clean(A[i] + B[j] + C[k]) for t in self.cells for i, j, k in [t]}
        self.expect(self.equal(b"", b""))
        self.additional_marks()
        # Each edge also lists the outer rows at which lifts are forbidden.
        for side, i, a, j, b, avoid in edges:
            assert side in (0, 2) and i != j and a != b
            L, M, _ = self.backward if side else self.forward
            output = L[i] + M[a]
            self.expect(self.equal(output, L[j] + M[b]))
            for row in avoid:
                assert row not in (i, j)
                for t in M:
                    self.expect(-self.equal(output, L[row] + t))
        for factor in self.forward:
            for a, b in combinations(factor, 2):
                self.expect(-self.equal(a, b))
        for factor in [A, C]:
            self.expect(*(-self.equal(a + b, b + a) for a, b in combinations(factor[1:], 2)))
        self.marked(left, 0)
        self.marked(right, 2)
        if self.m == self.count:
            return
        self.axes(left, 0, False)
        if self.m == self.count:
            return
        self.axes(right, 2, size == (4, 3, 5) and left[0] == 1 and right[0] == 0)
        if self.m == self.count:
            return
        multiplicity = Counter(self.values.values())
        labels = sorted(multiplicity)
        for x, count in multiplicity.items():
            if count == 1:
                self.expect(*{self.equal(x, y) for y in labels if x != y})
        for x, y, z in combinations(labels, 3):
            a, b, c = self.equal(x, y), self.equal(y, z), self.equal(x, z)
            self.expect(-a, -b, c)
            self.expect(-a, -c, b)
            self.expect(-c, -b, a)

    def check(self, orbit, size=(4, 3, 5), edges=()):
        self.structural(*orbit, size=size, edges=edges)
        assert self.top == self.n, (self.top, self.n)
        sizes = Counter()
        sizes["structural"] = self.count
        while self.count < self.m:
            row = self.row()
            facts = [self.words[-i] for i in row if i < 0]
            (goal,) = [self.words[i] for i in row if i > 0]
            if self.extra_step(facts, goal):
                sizes["derivation"] += 1
            elif deduce(facts, goal):
                sizes["substitution"] += 1
            elif consequence(facts, goal):
                sizes["overlap"] += 1
            else:
                raise ValueError(("implication", self.count, row, facts, goal))
        assert next(self.lines, None) is None
        return sizes


def controls(folder, universe):
    # A wrong equality in the input or a wrong marking must not pass.
    with (folder / "a" / "0.cnf").open() as stream:
        lines = list(stream)
    assert lines[2].split() == ["-2", "0"]
    for changed, k in [(lines[:2] + ["2 0"] + lines[3:], 0), (lines, 1)]:
        try:
            Earlier(changed).check(universe[k])
        except (ValueError, AssertionError):
            continue
        raise RuntimeError("accepted bad input")
    # Trivial g and i cannot force h to be trivial.
    for facts in ([b"e"], [b"e", b"ce"]):
        assert not deduce(facts, b"d") and not consequence(facts, b"d")
    print("PASS earlier negative controls")


def run(select):
    folder = Path(__file__).resolve().parent / ".work" / "prior"
    jobs = {"a": range(71), "b": range(73, 85), "71": [71]}
    universe = representatives()
    if not select:
        controls(folder, universe)
    counts = Counter()
    for label, cases in jobs.items():
        if select and label != select:
            continue
        for k in cases:
            path = folder / label / f"{k}.cnf"
            with path.open() as stream:
                audit = Earlier(stream)
                sizes = audit.check(universe[k])
            counts.update(sizes)
            print(
                k,
                audit.n,
                audit.m,
                sorted(sizes.items()),
                sha256(path.read_bytes()).hexdigest(),
                flush=True,
            )
            assert sum(sizes.values()) == audit.m
    print("PASS previous clause checks", sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", nargs="?", choices=["a", "b", "71"])
    run(parser.parse_args().part)
