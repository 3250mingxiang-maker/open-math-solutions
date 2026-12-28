"""Signed relators and constraints for simultaneous marks at both cuts.

This is the discovery side. The table checker reads DIMACS in order
and reconstructs the variables independently from the support list.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import combinations, permutations, product
import os

os.environ["KOUROVKA_NATIVE"] = "1"

from active_tables import FOURS, MIXED, cells
from avoid_search import Anchored, inverse, normalize, reduced
from portable import slow_refine
from relation_chain import add_witness
from small_triples import canonical
from word_oracle import fast_refine


def anchor(marks):
    return int(len(marks) == 2), marks[0][:2], marks[1][:2]


def directions(size, inputs, pair):
    A, B, C, _, _ = inputs
    yield pair[0], A, B, C, len(A)
    # In the mixed case a projected triangle only excludes its third
    # row. The fourth row on that side is allowed to supply extra lifts.
    end = 3 if size == MIXED and len(pair[1]) == 3 else len(C)
    yield pair[1], list(map(inverse, C)), list(map(inverse, B)), list(map(inverse, A)), end


def requirements(size, inputs, pair):
    positive, negative = set(), set()
    for S in inputs[:3]:
        for a, b in combinations(S, 2):
            negative.add(canonical(a + inverse(b)))
    for marks, L, M, _, end in directions(size, inputs, pair):
        for edge in cells(marks):
            i, j = edge[0]
            p = L[i] + M[j]
            for u, v in edge[1:]:
                positive.add(canonical(p + inverse(L[u] + M[v])))
            for k in sorted(set(range(end)) - {u for u, _ in edge}):
                for x in M:
                    negative.add(canonical(p + inverse(L[k] + x)))
    positive.discard(())
    return positive, negative


def replace(w, a, r):
    return reduced(tuple(t for i in w for t in (r if i == a else inverse(r) if i == -a else (i,))))


def simplify(size, pair):
    a, b = map(anchor, pair)
    inputs = normalize(*size, a, b)
    steps = []
    while True:
        positive, negative = requirements(size, inputs, pair)
        if () in negative or positive & negative:
            return None, steps
        options = []
        for p in sorted(positive):
            for j, i in enumerate(p):
                if p.count(i) + p.count(-i) > 1:
                    continue
                r = inverse(p[j+1:] + p[:j])
                G = [[replace(w, i, r) for w in S] for S in inputs[:3]]
                dest = (*G, *inputs[3:])
                new, _ = requirements(size, dest, pair)
                cost = sum(len(w) for S in G for w in S) + sum(map(len, new))
                options.append(((cost, len(p), p, j), dest))
        if not options:
            return inputs, steps
        (_, _, p, j), inputs = min(options, key=lambda t: t[0])
        steps.append((p, j))


def double_parallel(size, pair):
    # This final branch is used only after ruling out every D/T shape
    # and every D/D with different middle edges on at least one side.
    # It also needs the separate wide case below, including supports
    # having just one partner.
    return size == FOURS and all(len(side) == 2 and side[0] == side[1] for side in pair)


def indispensable(v, L, M, R, edge):
    # The marked product p is the only active one missing some fixed
    # opposite row. All other active values must use that row.
    i, a = edge[0]
    p = L[i] + M[a]
    can = []
    for k in sorted(set(range(4)) - {e[0] for e in edge}):
        pick = v.pool.id()
        can.append(pick)
        for t, b, c in product(range(4), M, R):
            if t == k:
                continue
            q = L[t] + b
            same = v.eq(q, p)
            uses = [v.eq(q, L[k] + d) for d in M]
            miss = [v.eq(q+c, x+y+z) for x,y,z in product(L,M,R) if z != c]
            v.add(-pick, same, *uses, *miss)
    v.add(*can)


def one_wide_product(v, size, inputs, pair):
    # In this branch a label at one cut has at least three lifts.
    # No activity or lower bound on the number of partners is required.
    assert double_parallel(size, pair)
    found = []
    for _, A, B, _, _ in directions(size, inputs, pair):
        for a, b, c in combinations(A, 3):
            for i, j, k in permutations(B, 3):
                mark = v.pool.id()
                found.append(mark)
                v.add(-mark, v.eq(a+i, b+j))
                v.add(-mark, v.eq(a+i, c+k))
    v.add(*found)


def enforce(v, size, inputs, pair, wide=False):
    for marks, L, M, R, end in directions(size, inputs, pair):
        for edge in cells(marks):
            i, j = edge[0]
            u = L[i] + M[j]
            for s, t in edge[1:]:
                v.add(v.eq(u, L[s] + M[t]))
            for k in sorted(set(range(end)) - {s for s, _ in edge}):
                for z in M:
                    v.add(-v.eq(u, L[k] + z))
            possible = []
            for w in R:
                g = v.pool.id()
                possible.append(g)
                for a, b, c in product(L, M, R):
                    if w != c:
                        v.add(-g, -v.eq(u + w, a + b + c))
            v.add(*possible)
            if size == FOURS and (len(edge) == 3 or (not wide and double_parallel(size, pair))):
                for k in range(len(R)):
                    v.add(*possible[:k], *possible[k + 1:])
            if not wide and double_parallel(size, pair):
                indispensable(v, L, M, R, edge)
    if wide:
        one_wide_product(v, size, inputs, pair)


def overlap_limits(v, size, inputs, pair):
    for _, L, M, _, _ in directions(size, inputs, pair):
        for transpose in (False, True):
            rows, cols = (M, L) if transpose else (L, M)

            def cell(x, y):
                return y + x if transpose else x + y

            used = {}
            for j, x in enumerate(rows):
                tail = rows[j + 1:]
                for y in cols:
                    a = cell(x, y)
                    for z in tail:
                        flag = used[x, y, z] = v.pool.id()
                        for w in cols:
                            v.add(flag, -v.eq(a, cell(z, w)))
                for y, t in combinations(cols, 2):
                    for shared in combinations(tail, len(cols) - 2):
                        v.add(*(-used[x, b, z] for b in (y, t) for z in shared))


class TableSearch(Anchored):
    separate_axes = False

    def __init__(self):
        super().__init__()
        self.witnesses = {}

    def add_table(self, size, pair, inputs, wide=False):
        enforce(self, size, inputs, pair, wide)
        overlap_limits(self, size, inputs, pair)
        self.setup(inputs)


def hard_step(v):
    try:
        slow_refine(v)
    except RuntimeError as error:
        if str(error) != "No implication found":
            raise
        add_witness(v)


def solve(size, pair, limit=1000000, joins=False, wide=False):
    inputs, steps = simplify(size, pair)
    if inputs is None:
        return None, 0, steps
    v = TableSearch()
    v.add_table(size, pair, inputs, wide)
    fallback = hard_step
    if joins:
        from join_search import JoinSearch
        fallback = JoinSearch()
    try:
        rounds = 0 if not v.solver.solve() else fast_refine(
            v, fallback, limit, lambda *counts: print("ROUNDS", *counts, flush=True))
        assert v.solver.get_status() is False
    finally:
        v.solver.delete()
    return v, rounds, steps
