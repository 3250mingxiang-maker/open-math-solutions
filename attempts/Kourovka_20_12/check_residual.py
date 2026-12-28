"""Reject one concrete partial equality pattern from sizes (3,4,4), overlap 1.

This is a small replay of the word deductions, not a search over the size class.
Letters 1,2,3 denote the nonidentity members of B, 4 the remaining member
of A, and 5,6 the remaining two members of C. A minus sign means inversion.
The listed relators are the true nonempty base words from a SAT assignment.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import defaultdict
from itertools import combinations
from small_triples import canonical, inverse, rotations


INPUT = [(-4, -3), (-5, -2, 1), (-6, -2, -4, 2, 2), (-6, -2, 1, 1, 5),
         (-4, 3, -2, -2), (-5, -3, -1, 3, 2), (-6, -1, -4, 3, 5),
         (-6, -3, 1, 3), (-6, -4, 1, 1, 2), (-6, -1, -1, 4, 1, 2),
         (-5, -4, 1, 2, 2), (-6, -2, -1, 4), (-5, -1, -4, 1, 3, 2),
         (-6, -3, -1, 4, 1), (-6, -3, -1, 4, 2, 5)]


def main():
    pos = {canonical(w): {i} for i, w in enumerate(INPUT)}
    while True:
        chosen = min(((len(w), len(p), -abs(x), w, x)
                      for w, p in pos.items() for x in set(w)
                      if w.count(x) + w.count(-x) == 1), default=None)
        if not chosen:
            break
        _, _, _, v, x = chosen
        j = v.index(x)
        rest = inverse(v[j+1:] + v[:j])
        print("Eliminate", x, "using", v, "giving", rest)
        rule = {x: rest, -x: inverse(rest)}
        reduced = {}
        for w, p in pos.items():
            z = canonical(tuple(c for t in w for c in rule.get(t, (t,))))
            q = p | pos[v] if x in w or -x in w else p
            if z and (z not in reduced or len(q) < len(reduced[z])):
                reduced[z] = q
        pos = reduced
    words = set(pos)
    for n in (1, 2):
        bound = max(6, min(map(len, words)) + 2)
        groups = defaultdict(list)
        for w in words:
            for r in rotations(w):
                for k in range(1, len(r)+1):
                    groups[r[:k]].append(r[k:])
        new = {canonical(u + inverse(v)) for parts in groups.values()
               for u, v in combinations(parts, 2) if len(u)+len(v) <= bound}
        words.update(new - {()})
        print("Round", n, "shortest relator length", min(map(len, words)))
    if not {(-1,), (-2,)} <= words:
        raise RuntimeError("No certified contradiction")
    print("PASS. Both generators 1 and 2 are trivial, contradicting distinctness in B.")


if __name__ == "__main__":
    main()

