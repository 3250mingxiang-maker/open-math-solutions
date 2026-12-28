"""Independent enumeration and log audit for the (3,4,5) calculation.

The search itself calls both SAT solvers. This file checks the finite cover
and the indexing of the logged results. Run with plain Python 3.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

from tree_search import trees, right_cases, reduce_word

HERE = Path(__file__).resolve().parent
ROWS = tuple(range(3))
EDGES = tuple(combinations(ROWS, 2))
CELLS = tuple((a, b) for i, j in EDGES for a, b in ((i, j), (j, i)))


def require(test, message):
    if not test:
        raise ValueError(message)


def left_grids():
    """Choose row entries independently, then test graph connectivity."""
    for data in product(tuple(permutations(range(4), 2)), repeat=3):
        g = {(i, j): b for i in ROWS
             for j, b in zip(sorted(set(ROWS) - {i}), data[i])}
        if any(g[i, j] == g[j, i] for i, j in EDGES):
            continue
        reached = {0}
        for _ in range(3):
            reached |= {g[j, i] for i, j in CELLS if g[i, j] in reached}
        if len(reached) == 4:
            yield tuple(g[k] for k in CELLS)


def audit_left(tables):
    seen = set()
    for t in tables:
        g = dict(zip(CELLS, t))
        orbit = {tuple(c[g[r[i], r[j]]] for i, j in CELLS)
                 for r in permutations(ROWS) for c in permutations(range(4))}
        require(not (seen & orbit), "Overlapping left orbits")
        require(t == min(orbit), "Wrong left representative")
        seen.update(orbit)
    require(seen == set(left_grids()), "Missing left grids")
    return len(seen)


def triangle_orbit(t):
    g = {edge: value for edge, value in zip(EDGES, t)}
    for (i, j), (a, b) in zip(EDGES, t):
        g[j, i] = (b, a)
    return {tuple(g[r[i], r[j]] for i, j in EDGES) for r in permutations(ROWS)}


def matching_orbit(t):
    return {pair for u in (t[0], t[0][::-1]) for v in (t[1], t[1][::-1])
            for pair in ((u, v), (v, u))}


def audit_right(t, i):
    g = dict(zip(CELLS, t))
    free = [set(range(4)) - {g[u,v] for v in ROWS if u != v} for u in ROWS]
    allowed = {p for f in free for p in permutations(f)}
    # Pick the labels at the six ends of a triangle in edge order.
    raw_tri = {(u,v,w) for u,v,w in product(allowed, repeat=3)
               if u[0] != v[0] and u[1] != w[0] and v[1] != w[1]}
    expected = {'matching': set(product(allowed, repeat=2)), 'triangle': raw_tri}
    seen = {'matching': set(), 'triangle': set()}
    result = []
    for kind, args, last in right_cases(t, 5):
        A, B, C, aa, cc = args
        require((len(A),len(B),len(C)) == (3,4,5), "Wrong size")
        require(not any([A[0], B[0], C[0]]), "Normalization")
        for a,b,c,d in aa:
            require(reduce_word(A[a]+B[b]) == reduce_word(A[c]+B[d]), "AB anchor")
        for a,b,c,d in cc:
            require(reduce_word(B[b]+C[a]) == reduce_word(B[d]+C[c]), "BC anchor")
        labels = tuple((b,d) for _,b,_,d in cc)
        edges = tuple((a,c) for a,_,c,_ in cc)
        if kind == 'triangle':
            require(edges == ((0,1),(0,2)) and last in allowed, "Triangle encoding")
            orbit = triangle_orbit(labels + (last,))
        else:
            require(edges == ((0,1),(2,3)) and last is None, "Matching encoding")
            orbit = matching_orbit(labels)
        require(not (seen[kind] & orbit), "Overlapping right orbits")
        seen[kind] |= orbit
        result.append((i, kind))
    require(seen == expected, "Incomplete right cover")
    print('Tree', i, 'oriented matchings and triangles',
          len(seen['matching']), len(seen['triangle']), 'orbits', len(result))
    return result


def audit_logs(cases):
    # The first job was stopped as it moved onto an already covered slice.
    parts = [('trees-345.log',0,57), ('mid-trees-345.log',57,72),
             ('last-trees-345.log',72,94)]
    rows = []
    for filename, start, stop in parts:
        text = (HERE/filename).read_text(encoding='utf-8-sig').splitlines()
        first_run = (start == 0 and text[0] == 'sizes 3 4 5 cases 94 slice 0 None')
        require(first_run or text[0] == f'sizes 3 4 5 cases 94 slice {start} {stop}',
                'Wrong header')
        if not first_run:
            require(text[-1].startswith('PASS 3 4 5 '), 'Incomplete slice')
            text.pop()
        require(len(text) == stop - start + 1, 'Unexpected row count')
        for k, s in enumerate(text[1:], start):
            r = s.split()
            require(len(r) == 9 and int(r[0]) == k and r[6:8] == ['UNSAT','x2'],
                    'Missing result')
            require((int(r[1]), r[2]) == cases[k], 'Case mismatch')
            rows.append(tuple(map(int,r[3:6])))
    totals = tuple(map(sum,zip(*rows)))
    require(totals == (3855604,51315,11705), 'Wrong totals')
    print('PASS.',len(rows),'two-engine UNSAT results, clauses/refinements/fallbacks',totals)


if __name__ == '__main__':
    tables = list(trees())
    require(len(tables) == 5, 'Expected five trees')
    print('Labelled connected left grids', audit_left(tables))
    cases = [case for i,t in enumerate(tables) for case in audit_right(t,i)]
    require(Counter(k for i,k in cases) == {'matching':27,'triangle':67}, 'Type counts')
    audit_logs(cases)
