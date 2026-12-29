"""Exact two-colour SAT search, direct checking, and target experiments."""
import os
for k in ['OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS']:
    os.environ[k] = '1'
from itertools import combinations
from collections import Counter
import random
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver


def check(g, vertex, edge, both=False):
    """Recompute both totals from the original graph, with no SAT variables."""
    assert not g.is_directed() and not g.is_multigraph() and not nx.number_of_selfloops(g)
    assert set(vertex) == set(g)
    assert set(edge) == {tuple(sorted(e)) for e in g.edges}
    assert set(vertex.values()) | set(edge.values()) <= {0, 1}
    totals = {}
    for v in g:
        totals[v] = [int(vertex[v] == c) + sum(edge[tuple(sorted((v,w)))] == c
                     for w in g[v]) for c in (0,1)]
        assert sum(totals[v]) == g.degree(v)+1
    for (u,v), col in edge.items():
        for c in ((0,1) if both else (col,)):
            assert totals[u][c] != totals[v][c], (u,v,c,totals)
    return {v:totals[v][1] for v in g}


def solve(g, *, both=False, red=None, cap=None, limit=None, proper_blue=False):
    """Literal 1 is True. A positive primary variable means red.
    Return None for UNSAT, raise TimeoutError if the conflict budget is hit.
    'red' fixes a target vector, 'cap' bounds it from above.
    """
    n = 1
    clauses = [[1]]
    def new():
        nonlocal n
        n += 1
        return n
    V = {v:new() for v in g}
    E = {tuple(sorted(e)):new() for e in g.edges}
    if red is None and cap is None and not proper_blue and V:
        clauses.append([-next(iter(V.values()))])  # global colour swap
    T = {}
    for v in g:
        # t[k] = (sum of first j bits >= k), including constant end markers.
        t = [1,-1]
        for x in [V[v]]+[E[tuple(sorted((v,w)))] for w in g[v]]:
            r = [1]
            for a,b in zip(t,t[1:]):
                y = new()  # y iff b or (a and x)
                clauses.extend([[-b,y],[-a,-x,y],[-y,b,a],[-y,b,x]])
                r.append(y)
            t = r+[-1]
        T[v] = t
        if red is not None:
            k = red[v]
            assert 0 <= k <= g.degree(v)+1
            clauses.extend([[t[k]],[-t[k+1]]])
        if cap is not None and cap < g.degree(v)+1:
            clauses.append([-t[cap+1]])
    for (u,v), x in E.items():
        for c in (0,1):
            guard = [] if both or (not c and proper_blue) else ([-x] if c else [x])
            for k in range(1, min(g.degree(u),g.degree(v))+2):
                i,j = (k,k) if c else (g.degree(u)+1-k,g.degree(v)+1-k)
                clauses.append(guard+[-T[u][i],T[u][i+1],-T[v][j],T[v][j+1]])
            if not guard:  # equality at zero also forbidden in a proper projection
                i,j = (0,0) if c else (g.degree(u)+1,g.degree(v)+1)
                clauses.append([-T[u][i],T[u][i+1],-T[v][j],T[v][j+1]])
    with Solver(name='cadical195', bootstrap_with=clauses) as sat:
        if limit is None:
            ok = sat.solve()
        else:
            sat.conf_budget(limit)
            ok = sat.solve_limited()
        if ok is None:
            raise TimeoutError()
        if not ok:
            return None
        m = set(sat.get_model())
    a,b = {v:int(x in m) for v,x in V.items()}, {e:int(x in m) for e,x in E.items()}
    r = check(g,a,b,both)
    if red is not None:
        assert red == r
    if cap is not None:
        assert all(k <= cap for k in r.values())
    if proper_blue:
        assert all(g.degree(v)-r[v] != g.degree(u)-r[u] for u,v in g.edges)
    return a,b


def descending_blue(g):
    # Grow a weighted maximum independent set at each decreasing blue level.
    # Among equally weighted sets, maximize size, then use lexicographic order.
    un = set(g)
    r = {}
    for b in range(len(g),-1,-1):
        eligible = [v for v in sorted(un) if g.degree(v)+1>=b]
        if not eligible:
            continue
        sets = (tuple(sorted(s)) for s in nx.find_cliques(nx.complement(g.subgraph(eligible))))
        best = max(sets,key=lambda s:(sum(g.degree(v)+1-b for v in s),len(s),s))
        for v in best:
            r[v] = g.degree(v)+1-b
            un.remove(v)
    assert not un and all(g.degree(u)-r[u]!=g.degree(v)-r[v] for u,v in g.edges)
    return r


def atlas():
    stats = Counter()
    firsts = {}
    for i,g in enumerate(nx.graph_atlas_g()):
        if not len(g) or not nx.is_connected(g):
            continue
        assert solve(g) is not None, i
        stats['solved',len(g)] += 1
        r = descending_blue(g)
        failures = []
        if solve(g,both=True) is None:
            failures.append('both')
        if solve(g,red=r) is None:
            failures.append('greedy')
            if solve(g,proper_blue=True) is None:
                failures.append('proper_blue')
        for t in failures:
            stats[t,len(g)] += 1
            if t not in firsts:
                firsts[t]=i
                print(t,'first',i,list(g.edges),'target',r,'witness',solve(g),flush=True)
    print(sorted(stats.items()))


if __name__ == '__main__':
    atlas()
