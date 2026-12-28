"""All rooted contact trees and pointed right actions of degree 1, 2 or 3.

Checks the two nontrivial degrees separately. Degree 1 is the unrestricted
SAT test, checked together with all the other degrees in the final replay.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import permutations, product

from avoid_search import reduced
from contacts import CASES, REPS, edge_words, in_H, normal_form, obstruction, prepared
from portable import conditionals, eliminable, slow_refine
from replay import pivot_image
from small_triples import Solver, inverse


def spanning_trees(edges):
    """Solve the chosen edges exactly, before imposing any new relations."""
    left, right, across = (edges[i, j] for i, j in ((0, 1), (0, 2), (1, 2)))
    for m, n in product(left, right):
        yield 0, inverse(m), inverse(n)
    for m, t in product(left, across):
        yield 1, inverse(m), reduced(inverse(t) + inverse(m))
    for n, t in product(right, across):
        yield 2, reduced(t + inverse(n)), inverse(n)


def tree_counts(case):
    A, B, C, _, _ = data = normal_form(case)
    edges = edge_words(data)
    sizes = Counter()
    possible = set()
    assert len(set(A)) == 4 and len(set(B)) == 3
    for center, v, w in spanning_trees(edges):
        sizes[center] += 1
        tails = {(): (), REPS[1]: v, REPS[2]: w}
        new_C = [reduced(c + inverse(REPS[j // 2]) + tails[REPS[j // 2]]) for j, c in enumerate(C)]
        if len(set(new_C)) == 5:
            possible.add((v, w))
    assert len(sizes) == 3 and possible
    print(
        "case",
        case,
        "multipliers",
        tuple(map(len, edges.values())),
        "trees by center",
        tuple(sizes[i] for i in range(3)),
        "distinct formally admissible pairs",
        len(possible),
    )
    return possible


def pointed(degree):
    """All possible x,y,u, up to choosing 0 = J and 1 = Ju when u is outside."""
    assert degree in (1, 2, 3)
    perms = list(permutations(range(degree)))
    stabilizer = [g for g in perms if g[0] == 0]
    for x, y, u in product(stabilizer, stabilizer, perms):
        if degree > 1 and u[0] != 1:
            continue
        reach = {0}
        for _ in range(degree):
            reach |= {g[i] for g in (x, y, u) for i in reach}
        if len(reach) == degree:
            yield (x, y, u)


def action(gens):
    act = {}
    for i, g in zip((1, 2, 3, -4, -5), gens, strict=True):
        act[i] = g
        act[-i] = tuple(g.index(t) for t in range(len(g)))
    return act


def image(w, act):
    state = tuple(range(len(act[1])))
    for i in w:
        state = tuple(act[i][j] for j in state)
    return state


def assignments(trees, degree):
    """Determine v,w from all spanning trees, retaining the entire permutation."""
    perms = list(permutations(range(degree)))
    identity = perms[0]
    for g in pointed(degree):
        partial = action((*g, identity, identity))
        # A full pair of images, not just the two cosets of 0.
        allowed = {(image(v, partial), image(w, partial)) for v, w in trees}
        for pair in product(perms, repeat=2):
            yield action(g + pair), pair in allowed


def extend(v, model, hwords):
    """Every added clause is valid WITHOUT the current action assumption."""
    positives = [(w, i) for w, i in hwords if w and i in model]
    extra = set()
    for p, i in positives:
        if eliminable(p):
            for w, j in positives:
                if i != j and obstruction(pivot_image(p, w)):
                    extra.add(tuple(sorted((-i, -j))))
    if not extra:
        words, ids = zip(*v.base)
        pos = [t for t, i in enumerate(ids) if t and i in model]
        for t, premises in conditionals(words, pos):
            extra.add((ids[t], *(-ids[i] for i in premises)))
    if not extra:
        old = len(v.cnf)
        slow_refine(v)
        assert len(v.cnf) == old + 1 and not (set(v.cnf[-1]) & model)
        return 1
    for c in sorted(extra):
        assert not (set(c) & model)
        v.add(*c)
    return len(extra)


def check(case):
    trees = tree_counts(case)
    v = prepared(case)
    hwords = in_H(v)
    # The three cuts of a connected graph on three vertices.
    edges = edge_words(v.args)
    for a in range(3):
        v.add(
            *sorted(
                {
                    v.eq(m + REPS[j], REPS[i])
                    for (i, j), ms in edges.items()
                    if a in (i, j)
                    for m in ms
                }
            )
        )
    tests = []
    v.solver.set_phases([-i for w, i in hwords if w])
    for degree in range(1, 4):
        perms = tuple(range(degree))
        tried = rejected = refinements = 0
        for act, admissible in assignments(trees, degree):
            tried += 1
            if not admissible:
                rejected += 1
                continue
            if degree == 1:
                continue
            # Even for a non-faithful action, a true relator has trivial image.
            assume = [-i for w, i in v.rel.items() if image(w, act) != perms]
            while v.solver.solve(assumptions=assume):
                refinements += extend(v, set(v.solver.get_model()), hwords)
            tests.append(assume)
        assert tried == (1, 4, 252)[degree - 1] and rejected < tried
        print(
            "degree",
            degree,
            "transitive assignments",
            tried,
            "rejected by trees",
            rejected,
            "SAT tests",
            tried - rejected if degree > 1 else "unrestricted",
            "new clauses",
            refinements,
        )
    v.solver.delete()
    assert tests
    with Solver(name="glucose4", bootstrap_with=v.cnf) as second:
        for test in tests:
            assert second.solve(assumptions=test) is False
    print("PASS", case, "nontrivial actions tested by CaDiCaL and Glucose", len(tests))


if __name__ == "__main__":
    for k in CASES:
        check(k)
