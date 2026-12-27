"""Search for local obstructions to grouping a triple, using one SAT solver.

Run with Python 3 and python-sat (CaDiCaL 1.9.5). See verify_obstruction.py
for an independent, solver-free check of the reported witness.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

from verify_obstruction import S, mul, counts, singles


def search(ambient):
    pool = IDPool()
    with Solver(name="cadical195") as sat:
        def conjunction(*lits):
            v = pool.id()
            for x in lits:
                sat.add_clause([-v, x])
            sat.add_clause([v] + [-x for x in lits])
            return v

        def disjunction(lits):
            return -conjunction(*(-x for x in lits))

        def at_least_two(lits):
            sat.append_formula(CardEnc.atleast(list(lits), bound=2, vpool=pool,
                                              encoding=EncType.seqcounter))

        def binary(L, R):
            buckets = defaultdict(list)
            for a, x in L.items():
                for b, y in R.items():
                    buckets[mul(a, b)].append(conjunction(x, y))
            # Exactly one input pair iff at least one and no two.
            one = [conjunction(disjunction(vs),
                               *(-conjunction(x, y) for x, y in combinations(vs, 2)))
                   for vs in buckets.values()]
            at_least_two(one)
            # Collapse the inner product to its support for a grouped cut.
            return {g: disjunction(vs) for g, vs in buckets.items()}

        A, B, C = [{g: pool.id() for g in ambient} for _ in range(3)]
        for factor in (A, B, C):
            at_least_two(factor.values())
        choices = [x for factor in (A, B, C) for x in factor.values()]
        P, Q = binary(A, B), binary(B, C)
        binary(P, C)
        binary(A, Q)
        paths = defaultdict(list)
        for a, b, c in product(A, B, C):
            paths[mul(mul(a, b), c)].append(conjunction(A[a], B[b], C[c]))
        for vs in paths.values():
            for j, x in enumerate(vs):
                sat.add_clause([-x] + vs[:j] + vs[j+1:])

        bound = len(choices)
        with ITotalizer(lits=choices, ubound=bound-1, top_id=pool.top) as total:
            sat.append_formula(total.cnf)
            print("SAT variables and clauses", sat.nof_vars(), sat.nof_clauses())
            while sat.solve(assumptions=[] if bound == len(choices)
                            else [-total.rhs[bound]]):
                model = set(sat.get_model())
                a, b, c = [tuple(g for g, x in part.items() if x in model)
                           for part in (A, B, C)]
                p, q = counts(a, b), counts(b, c)
                assert min(map(len, (a, b, c))) >= 2
                assert min(len(singles(v)) for v in (p, q, counts(p, c), counts(a, q))) >= 2
                assert not singles(Counter(mul(mul(x, y), z) for x, y, z in product(a, b, c)))
                size = sum(map(len, (a, b, c)))
                assert size <= bound
                print("SAT", size, [[ambient.index(g) for g in part] for part in (a, b, c)])
                bound = size - 1
            print("UNSAT at total size <=", bound, "within the 14-element pool")
            return bound + 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(S) == 14 and not singles(counts(S, S))
    minimum = search(S)
    assert minimum == 17
