"""Check the two-generator permutation argument of Section 16.

The tables are partial. A new image may be outside every named point,
even for actions of infinite degree. No SAT solver or imported search code.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product

# Right actions. Walks are o a, o a^-1, o b, o a^-1 b, p b^-1,
# q b^-1, p b^-1 a, q b^-1 a, with letters numbered from 1.
STEPS = ((0, 1), (0, -1), (0, 2), (2, 2), (1, -2), (2, -2), (5, 1), (6, 1))


def walks(steps, points=(0,), edges=None):
    """Name points by first discovery, extending both maps and their inverses."""
    if edges is None:
        edges = {}
    if not steps:
        yield points, edges
        return
    (source, letter), *rest = steps
    here = points[source]
    if (here, letter) in edges:
        yield from walks(rest, points + (edges[here, letter],), edges)
        return
    for there in range(max(points) + 2):
        if (there, -letter) not in edges:
            ext = {(here, letter): there, (there, -letter): here}
            yield from walks(rest, points + (there,), edges | ext)


def tables():
    # Infinite orbit not ruled out until we actually have a closed two-set.
    passed = []
    for points, edges in walks(STEPS):
        o, p, q, r, s, t, _u, v, w = points
        first = {p, q, r, s}
        second = {q, r, s, v, w}
        if len(first) != 2 or len(second) != 2:
            continue
        assert first == second
        closed = all(edges.get((i, j)) in first for i in first for j in (1, 2))
        if closed:
            assert o in first and len(set(points)) == 2
            kind = "closed"
        elif o == p:
            # a fixes o, b sends o to r, r b^-1 = o but o b^-1 != r.
            assert first == {o, r} and edges[r, -2] == o and t != r
            assert edges[t, 1] == r and edges[o, 1] == o
            kind = "I"
        else:
            # c=b^-1 a sends s to o (outside), and fixes p.
            assert first == {p, s} and o not in first
            assert edges[edges[s, -2], 1] == o and edges[edges[p, -2], 1] == p
            assert edges[o, 2] == p and edges[p, 2] == s
            kind = "II"
        # The other row being exceptional would give c^2 = b^(-2).
        # Check at p, allowing as many new point names as the walks need.
        if not closed:
            extra = ((1, -2), (9, 1), (10, -2), (11, 1), (1, -2), (13, -2))
            pairs = {(a[12], a[14]) for a, _ in walks(extra, points, edges)}
            assert pairs and all(i != j for i, j in pairs)
        passed.append((points, edges, first, kind))
    return passed


def test_two_rows(rows):
    # Check whether two copies can occupy the very same two sites.
    # The second displayed pair of S-labels is shifted on the right by d.
    # Thus first * d = first, which eliminates type II from either row.
    retained = 0
    for (_, m, f, k), (_, n, g, h) in product(rows, repeat=2):
        if k == "closed" or h == "closed":
            continue
        if k == "II" or h == "II":
            continue
        assert k == h == "I"
        # The second copy interchanges a and b. Identify its two sites
        # with the first two sites in every possible order.
        for i in f:
            rename = {0: i, next(iter(g - {0})): next(iter(f - {i}))}
            compatible = True
            for (x, j), y in n.items():
                if x in g and y in g:
                    a = (3 - abs(j)) * (1 if j > 0 else -1)
                    if m.get((rename[x], a), rename[y]) != rename[y]:
                        compatible = False
            retained += int(compatible)
    assert retained == 0
    return retained


def main():
    rows = tables()
    counts = Counter(t for _, _, _, t in rows)
    assert counts == {"closed": 3, "I": 1, "II": 1}
    for points, _, _, kind in rows:
        print(kind, points)
    print("Two normal rows, open pairs surviving:", test_two_rows(rows))
    print("PASS. Both open patterns also contradict the other-row square relation.")


if __name__ == "__main__":
    main()
