"""Find short group derivations for residual SAT assignments.

The search order, length limits and integer cost comparisons affect only
which witness is tried. A miss produces no clause. Every accepted clause
carries a witness that can be checked from its own signed literals.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import defaultdict
from heapq import heappop, heappush
from itertools import product

from portable import eliminable
from replay import pivot_image
from small_triples import canonical, inverse, rotations


def change(w, a, b):
    assert abs(a) != abs(b)
    return canonical(tuple(t for x in w for t in (
        (a, b) if x == a else (-b, -a) if x == -a else (x,)
    )))


def order(w):
    return len(w), w


def merge(facts, goals, cap, width):
    """Saturate by cyclic overlaps, keeping a derivation of each new word."""
    parent = {}
    pending = []
    store = defaultdict(list)
    for w in facts:
        parent[w] = None
        if len(w) <= width + 4:
            heappush(pending, order(w))
    if set(parent) & goals.keys():
        return min(set(parent) & goals.keys(), key=order), []
    if () in goals:
        return (), []

    def witness(goal):
        steps = []
        seen = set()

        def visit(w):
            if w in seen or parent[w] is None:
                return
            seen.add(w)
            a, b = parent[w]
            visit(canonical(a))
            visit(canonical(b))
            steps.append(("join", a, b))

        visit(goal)
        return goal, steps

    for _ in range(cap):
        if not pending:
            return None
        _, w = heappop(pending)
        for a in sorted(rotations(w)):
            for k in range(1, len(a)+1):
                x = a[k:]
                for b in store[a[:k]]:
                    if len(x) + len(b) - k > width:
                        continue
                    y = b[k:]
                    if x and y and (x[0] == y[0] or x[-1] == y[-1]):
                        continue
                    z = canonical(inverse(x) + y)
                    if z and z not in parent:
                        parent[z] = a, b
                        if z in goals:
                            return witness(z)
                        heappush(pending, order(z))
                store[a[:k]].append(a)
    return None


def collapse(facts, goals, improve):
    steps = []
    while True:
        here = set(facts) | {()}
        hits = here & goals.keys()
        if hits:
            return goals[min(hits, key=order)], steps
        picks = sorted((w for w in facts if eliminable(w)), key=order)
        if picks:
            p = picks[0]
            steps.append(("eliminate", p))

            def apply(w):
                return pivot_image(p, w)
        elif improve:
            letters = sorted({i for w in facts for t in w for i in (t, -t)})
            options = (
                (sum(len(change(w, a, b)) for w in facts), a, b)
                for a, b in product(letters, repeat=2) if abs(a) != abs(b)
            )
            score, a, b = min(options, default=(0, 0, 0))
            if not a or score >= sum(map(len, facts)):
                break
            steps.append(("basis", a, b))

            def apply(w):
                return change(w, a, b)
        else:
            break
        facts = {apply(w) for w in facts} - {()}
        goals = {apply(w): i for w, i in goals.items()}
    return facts, goals, steps


def inversion(have, targets):
    """A nontrivial element inverted by a second one has a rigid normal form."""
    for rel in sorted(have):
        if len(rel) != 4:
            continue
        for a, b, c, d in sorted(rotations(rel)):
            if a != -c or b != d or abs(a) == abs(b) or canonical((b,)) not in targets:
                continue
            for w in sorted(have):
                if not set(w) <= {a, -a, b, -b}:
                    continue
                x, y = 0, 0
                for i in w:
                    if abs(i) == abs(a):
                        x += 1 if i == a else -1
                    else:
                        y += (1 if i == b else -1) * (1 if x % 2 == 0 else -1)
                if x or y:
                    return targets[canonical((b,))], ("inversion", a, b, w)
    return None


def invertible_pair(have, targets, steps):
    # A change of basis also tests equal squares of two signed letters.
    hit = inversion(have, targets)
    if hit:
        return hit[0], steps + [hit[1]]
    letters = sorted({s for w in have if len(w) == 4 for i in w for s in (i, -i)})
    for i, j in product(letters, repeat=2):
        if abs(i) == abs(j) or canonical((i, j)) not in targets:
            continue
        if canonical((i, i, j, j)) not in have:
            continue
        changed = {change(w, i, -j) for w in have}
        test = {change(w, i, -j): t for w, t in targets.items()}
        hit = inversion(changed, test)
        if hit:
            return hit[0], steps + [("basis", i, -j), hit[1]]
    return None


def prove(facts, goals):
    """Return the original goal identifier and a derivation, if found."""
    versions = []
    for improve in (False, True):
        v = collapse(facts, goals, improve)
        if len(v) == 2:
            return v
        if not versions or v != versions[0]:
            versions.append(v)
    for have, targets, steps in versions:
        match = invertible_pair(have, targets, steps)
        if match:
            return match
    for width, cap in ((9, 75), (12, 130), (16, 160), (20, 200)):
        for have, targets, steps in versions:
            result = merge(have, targets, cap, width)
            if result:
                conclusion, extra = result
                return targets[conclusion], steps + extra
    return None


def add_witness(v):
    model = set(v.solver.get_model())
    yes = {w: i for w, i in v.base if w and i in model}
    no = {w: i for w, i in v.base if i not in model}
    found = prove(set(yes), no)
    if not found:
        raise RuntimeError("Unresolved group assignment")
    target, steps = found
    v.add(target, *(-i for i in sorted(yes.values())))
    v.witnesses[len(v.cnf)] = steps
