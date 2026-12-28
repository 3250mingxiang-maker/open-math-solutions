"""Rule out small triples in any binary unique-product group.

Use python-sat, a single thread, and no finite ambient-group assumption.
Every solver variable attached to a word means that it equals the identity.
Only logically necessary constraints are added. An unresolved SAT model would
not certify a group. Each UNSAT result is rechecked by a second SAT engine.
See solution.md for the normalization and the meaning of the size bound.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def inverse(w):
    return tuple(-x for x in reversed(w))


def rotations(w):
    return {v[i:] + v[:i] for v in (w, inverse(w)) for i in range(len(w))}


@lru_cache(maxsize=200000)
def canonical(word):
    """A relator can be freely and cyclically reduced, inverted and rotated.
    In a torsion-free group a positive power is trivial iff its base is.
    """
    stack = []
    for x in word:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    w = tuple(stack)
    while w and w[0] == -w[-1]:
        w = w[1:-1]
    if not w:
        return ()
    for d in range(1, len(w)//2 + 1):
        if len(w) % d == 0 and w[:d] * (len(w)//d) == w:
            w = w[:d]
            break
    return min(rotations(w))


class Search:
    def __init__(self, directional=False):
        self.directional = directional
        self.pool = IDPool()
        self.rel = {}
        self.cnf = []
        self.solver = Solver(name="cadical195")
        self.add(self.eq(()))

    def add(self, *clause):
        self.cnf.append(clause)
        self.solver.add_clause(clause)

    def eq(self, u, v=()):
        w = canonical(u + inverse(v))
        if w not in self.rel:
            self.rel[w] = self.pool.id()
        return self.rel[w]

    def triangle(self, i, j, k):
        # Any two of the three equalities imply the third.
        self.add(-i, -j, k)
        self.add(-i, -k, j)
        self.add(-j, -k, i)

    def two(self, cells, words, coord):
        # A marked cell must be first in its output class, and all cells
        # of that class must agree on coord. With total output fixed,
        # specifying the chosen side of a binary split fixes the other.
        marks = []
        for i, x in enumerate(cells):
            flag = self.pool.id()
            marks.append(flag)
            for j, y in enumerate(cells):
                if j < i or x[coord] != y[coord]:
                    self.add(-flag, -self.eq(words[x], words[y]))
        for clause in CardEnc.atleast(marks, bound=2, vpool=self.pool,
                                     encoding=EncType.seqcounter).clauses:
            self.add(*clause)

    def problem(self, l, m, r, overlap):
        # An AB collision uses middle indices 0,1. A BC collision uses
        # 0,1 or 0,2 or 2,3 according to the maximum possible overlap.
        gen = iter(range(1, l + m + r + 1))
        B = [()] + [(next(gen),) for _ in range(m-1)]
        A = [(), B[1]] + [(next(gen),) for _ in range(l-2)]
        c1 = B[1] if overlap == 2 else (B[2] if overlap == 1 else inverse(B[2]) + B[3])
        C = [(), c1] + [(next(gen),) for _ in range(r-2)]
        for F in (A, B, C):
            for a, b in combinations(F, 2):
                self.add(-self.eq(a, b))
        # Each outer factor contains 1, and cannot be pairwise commuting.
        for F in (A, C):
            self.add(*[-self.eq(a+b, b+a) for a, b in combinations(F[1:], 2)])
        cells = list(product(range(l), range(m), range(r)))
        w = {(i, j, k): A[i] + B[j] + C[k] for i, j, k in cells}
        for x in cells:
            self.add(*(self.eq(w[x], w[y]) for y in cells
                       if sum(i != j for i, j in zip(x, y)) >= 2))
        self.two(cells, w, 0)
        self.two(cells, w, 2)
        self.two([x for x in cells if x[2] == 0], w, 1)
        self.two([x for x in cells if x[0] == 0], w, 1)
        if self.directional:
            # Choose one critical AB collision avoiding the left direction A[1]
            # and one critical BC collision avoiding the right direction C[1].
            # Both involve an outer index beyond 0,1, which can be called 2.
            for side in (0, 2):
                choices = []
                for x in cells:
                    if x[side] != 2:
                        continue
                    ind = self.pool.id()
                    choices.append(ind)
                    for y in cells:
                        if y[2-side] != x[2-side]:
                            self.add(-ind, -self.eq(w[x], w[y]))
                        elif y[side] != 2:
                            u = (A[y[0]] + inverse(A[2]) if side == 0
                                 else inverse(C[2]) + C[y[2]])
                            z = A[1] if side == 0 else C[1]
                            for direction in (z, inverse(z)):
                                self.add(-ind, -self.eq(w[x], w[y]), -self.eq(u, direction))
                self.add(*choices)
        if overlap < 2:
            for i, j in combinations(range(m), 2):
                left = {self.eq(a+B[i], b+B[j]) for a in A for b in A if a != b}
                for k, t in combinations(range(m), 2):
                    if len({i, j} & {k, t}) <= overlap:
                        continue
                    right = {self.eq(B[k]+a, B[t]+b) for a in C for b in C if a != b}
                    for u, v in product(sorted(left), sorted(right)):
                        self.add(-u, -v)
        for a, b, c in combinations(sorted(set(w.values())), 3):
            self.triangle(self.eq(a, b), self.eq(a, c), self.eq(b, c))
        self.base = list(self.rel.items())

    def overlaps(self):
        # From relators p*u, p*v and u*v^-1, any two imply the third.
        # Length cutoffs only skip implications, never forbid a model.
        seen = set()
        for _ in range(2):
            groups = defaultdict(list)
            for w, i in list(self.rel.items()):
                for t in sorted(rotations(w)):
                    for d in range(1, len(t)+1):
                        groups[t[:d]].append((t[d:], i))
            for bucket in groups.values():
                if self.directional:
                    bucket.sort(key=lambda pair: len(pair[0]))
                for (u, i), (v, j) in combinations(bucket, 2):
                    if self.directional:
                        # Only a performance shortcut. Omit some consequences.
                        if len(u) > 2 or (u and v and (u[0] == v[0] or u[-1] == v[-1])):
                            continue
                    length = len(u) + len(v)
                    if length > 6 or (length > 4 and min(len(u), len(v)) > 2):
                        continue
                    z = canonical(u + inverse(v))
                    if not z or (len(z) > 4 and z not in self.rel):
                        continue
                    k = self.eq(z)
                    key = tuple(sorted((i, j, k)))
                    if key not in seen:
                        seen.add(key)
                        self.triangle(i, j, k)

    def refine(self):
        """Derive Horn implications from each residual candidate.

        An entry (word, premises) in positive records that the word is
        trivial if all original relators in premises are true. For an
        entry (word, i, premises) in negative, the word's triviality is
        equivalent to variable i under those premises.
        """
        for iteration in range(100000):
            if not self.solver.solve():
                return iteration
            model = set(self.solver.get_model())
            positive = {w: frozenset([i]) for w, i in self.base if i in model and w}
            negative = [(w, i, frozenset()) for w, i in self.base if i not in model]
            learned = set()
            for _ in range(16):
                for w, i, p in negative:
                    if not w:
                        learned.add((i, p))
                    elif w in positive:
                        learned.add((i, p | positive[w]))
                if learned:
                    break
                pivot = min(((len(w), len(p), -abs(c), w, c)
                             for w, p in positive.items() for c in set(w)
                             if w.count(c) + w.count(-c) == 1), default=None)
                if pivot:
                    # Rotate v to c*rest and substitute c = inverse(rest).
                    _, _, _, v, c = pivot
                    t = v.index(c)
                    repl = inverse(v[t+1:] + v[:t])
                    rule = {c: repl, -c: inverse(repl)}

                    def sub(w, p):
                        if c not in w and -c not in w:
                            return w, p
                        new = tuple(d for x in w for d in rule.get(x, (x,)))
                        return canonical(new), p | positive[v]

                    negative = [(z, i, q) for w, i, p in negative for z, q in [sub(w, p)]]
                    smaller = {}
                    for w, p in positive.items():
                        z, q = sub(w, p)
                        if z and (z not in smaller or len(q) < len(smaller[z])):
                            smaller[z] = q
                    positive = smaller
                else:
                    # A bounded round of consequences by common-prefix cancellation.
                    groups = defaultdict(list)
                    for w, p in positive.items():
                        if len(w) <= 15:
                            for x in sorted(rotations(w)):
                                for k in range(1, len(w)+1):
                                    groups[x[:k]].append((x[k:], p))
                    extra = {}
                    for entries in groups.values():
                        for (u, p), (v, q) in combinations(entries, 2):
                            if len(u)+len(v) > 9:
                                continue
                            z = canonical(u + inverse(v))
                            if not z or z in positive:
                                continue
                            if z not in extra or len(p | q) < len(extra[z]):
                                extra[z] = p | q
                    if not extra:
                        break
                    for z in sorted(extra, key=lambda a: (len(a), len(extra[a])))[:50]:
                        positive[z] = extra[z]
            if not learned:
                raise RuntimeError("Unresolved SAT assignment, no bound certified")
            for i, p in sorted(learned, key=lambda pair: (pair[0], sorted(pair[1]))):
                if i in model or not p <= model:
                    raise RuntimeError("Failed to exclude the proposed assignment")
                self.add(i, *[-j for j in sorted(p)])
        raise RuntimeError("Refinement limit reached, no bound certified")

    def run(self, l, m, r, overlap):
        self.problem(l, m, r, overlap)
        self.overlaps()
        rounds = self.refine()
        self.solver.delete()
        # Rebuild the final propositional instance from scratch in a different engine.
        with Solver(name="glucose4", bootstrap_with=self.cnf) as second:
            if second.solve():
                raise RuntimeError("SAT solvers disagree")
        print(f"{l} {m} {r}  {overlap}  {len(self.rel)}  {len(self.cnf)}  {rounds}  UNSAT x2",
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true",
                        help="run the two (3,3,5) cases with the directional constraints")
    args = parser.parse_args()
    start = monotonic()
    print("A B C  overlap  relators  clauses  refinements  result", flush=True)
    if args.extra:
        for overlap in (2, 1):
            Search(directional=True).run(3, 3, 5, overlap)
        print(f"PASS 2 extra cases in {monotonic()-start:.1f} seconds")
        return
    tested = 0
    for total in range(8, 11):
        for m in range(2, total-5):
            for l in range(3, (total-m)//2+1):
                r = total-l-m
                for overlap in range(2, max(-1, 3-m), -1):
                    Search().run(l, m, r, overlap)
                    tested += 1
    if tested != 11:
        raise RuntimeError(f"Expected 11 cases, ran {tested}")
    print(f"PASS {tested} cases in {monotonic()-start:.1f} seconds")


if __name__ == "__main__":
    main()
