"""Small-graph and structured searches for Wang's D-colouring conjecture.

All colourings are checked by enumerating stars and books (spines and tips).
No inference about failure is made from greedy colouring alone.
"""
import os
for var in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"

import json
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import networkx as nx


def graph_data(g):
    n = g.number_of_nodes()
    assert not g.is_directed() and not g.is_multigraph()
    assert set(g) == set(range(n)) and not nx.number_of_selfloops(g)
    adj = [sum(1 << y for y in g[x]) for x in range(n)]
    d = max(map(int.bit_count, adj), default=0)
    edges = [(x, y) for x in g for y in g[x] if x < y]
    edges.sort()
    return n, d, adj, edges


def conflicts(n, adj, edges):
    star = [0] * n
    for i, (x, y) in enumerate(edges):
        star[x] |= 1 << i
        star[y] |= 1 << i
    # Edges with at least one endpoint in a common neighbourhood and
    # the other in the union, together with the two stars.
    H = []
    for i, (x, y) in enumerate(edges):
        common, union = adj[x] & adj[y], adj[x] | adj[y]
        S = star[x] | star[y]
        while common:
            low = common & -common
            z = low.bit_length() - 1
            common ^= low
            S |= star[z]
            outside = adj[z] & ~union
            while outside:
                b = outside & -outside
                outside ^= b
                S &= ~(star[z] & star[b.bit_length() - 1])
        H.append(S ^ (1 << i))
    return H


def literal_check(g, edges, colors, k, H=None):
    assert len(edges) == len(colors) == g.number_of_edges()
    assert all(isinstance(a, int) and 0 <= a < k for a in colors)
    index = {e: i for i,e in enumerate(edges)}
    def edge(x,y):
        return index[(min(x,y),max(x,y))]
    J = [0] * len(edges)
    def rainbow(indices):
        assert len({colors[i] for i in indices}) == len(indices)
        if H is not None:
            b = sum(1 << i for i in indices)
            for i in indices:
                J[i] |= b ^ (1 << i)
    for x in g:
        rainbow([edge(x,y) for y in g[x]])
    for a,b in edges:
        # All triangles over a given spine form a book. Its edges are
        # pairwise incident or in a two-tip diamond, so it is rainbow.
        tips = g[a].keys() & g[b].keys()
        rainbow([edge(a,b)] + [edge(z,x) for x in tips for z in (a,b)])
    if H is not None:
        assert H == J


def bits(s):
    while s:
        t = s & -s
        s ^= t
        yield t.bit_length()-1


def peel(H, k):
    active = (1 << len(H)) - 1
    order = []
    while True:
        layer = [i for i in bits(active) if (active & H[i]).bit_count() < k]
        if not layer:
            return active,order
        active ^= sum(1 << i for i in layer)
        order.extend(layer)


def core_components(H, active):
    while active:
        front = active & -active
        component = 0
        while front:
            component |= front
            active ^= front
            nxt = 0
            for i in bits(front):
                nxt |= H[i]
            front = nxt & active
        yield component


def first_free(S):
    return ((S + 1) & ~S).bit_length()-1


def color(H, core, order):
    colors = [-1] * len(H)
    for component in core_components(H,core):
        pending = set(bits(component))
        sat = {i:0 for i in pending}
        deg = {i:(H[i] & component).bit_count() for i in pending}
        while pending:
            i = max(pending, key=lambda j:(sat[j].bit_count(), deg[j], -j))
            pending.remove(i)
            component ^= 1 << i
            colors[i] = c = first_free(sat[i])
            for j in bits(component & H[i]):
                sat[j] |= 1 << c
                deg[j] -= 1
    done = core
    for i in reversed(order):
        used = 0
        for j in bits(H[i] & done):
            used |= 1 << colors[j]
        colors[i] = first_free(used)
        done |= 1 << i
    return colors


def sat_coloring(H,k):
    from pysat.solvers import Solver
    # Colour symmetry breaking via a greedily constructed clique.
    P = (1 << len(H)) - 1
    clique = []
    while P:
        i = max(bits(P), key=lambda i:(H[i] & P).bit_count())
        clique.append(i)
        P &= H[i]
    if len(clique)>k:
        return None
    def lit(i,c):
        return i*k+c+1
    with Solver(name="cadical195") as solver:
        for c,i in enumerate(clique):
            solver.add_clause([lit(i,c)])
        for i,J in enumerate(H):
            solver.add_clause([lit(i,c) for c in range(k)])
            for j in bits(J & ((1 << i)-1)):
                for c in range(k):
                    solver.add_clause([-lit(i,c),-lit(j,c)])
        if not solver.solve():
            return None
        model = set(solver.get_model())
        return [next(c for c in range(k) if lit(i,c) in model) for i in range(len(H))]


def families():
    for g in nx.graph_atlas_g():
        yield "atlas",g
    for n in range(8,25):
        for d in range(1,n):
            if n*d % 2: continue
            for j in range(6):
                seed = n*10000+d*10+j
                g = nx.random_regular_graph(min(d,n-1-d), n, seed=seed)
                if d > n-1-d: g = nx.complement(g)
                yield "regular",g
    for n in range(8,21):
        for mask in range(1 << (n//2)):
            offsets = [x+1 for x in bits(mask)]
            g = nx.circulant_graph(n,offsets)
            yield "circulant",g
    for n in range(8,21):
        for sizes in partitions(n):
            yield "multipartite",nx.complete_multipartite_graph(*sizes)
    for b in range(4,11):
        for t in range(2,6):
            for g in (nx.cycle_graph(b), nx.complement(nx.cycle_graph(b)),
                      nx.path_graph(b)):
                for h in (nx.complete_graph(t), nx.empty_graph(t)):
                    yield "blowup",nx.convert_node_labels_to_integers(nx.lexicographic_product(g,h))
    rng = Random(260606831)
    for n in (10,14,18,24,32,40):
        for j in range(80):
            p = rng.uniform(.48,.99)
            yield "random",nx.gnp_random_graph(n,p,seed=rng)


def partitions(n,lo=1):
    if n==0:
        yield ()
    for a in range(lo,n+1):
        for rest in partitions(n-a,a):
            yield (a,)+rest


def main():
    counts = {}
    largest = {}
    last = None
    for family,g in families():
        if last != family:
            if last: print(last,dict(counts[last]),flush=True)
            last = family
        stats = counts.setdefault(family,Counter())
        stats["instances"] += 1
        n,d,adj,E = graph_data(g)
        k = comb(d+1,2)
        H = conflicts(n,adj,E)
        core,order = peel(H,k)
        if any(A.bit_count()>=k for A in H): stats["degree_ge_k"] += 1
        if core: stats["nonempty_core"] += 1
        colors = color(H,core,order)
        force_sat = bool(core) and n<=12 and stats["sat"]<25
        if max(colors,default=-1)>=k or force_sat:
            stats["sat"] += 1
            colors = sat_coloring(H,k)
            if colors is None:
                Path("candidate.json").write_text(json.dumps(dict(n=n,d=d,E=E)))
                raise RuntimeError("SAT obstruction requires independent proof")
        literal_check(g,E,colors,k,H)
        if max(colors,default=-1)+1 == k: stats["used_bound"] += 1
        for C in core_components(H,core):
            S = {v for i in bits(C) for v in E[i]}
            score = len(S)/(d+1)
            if score > largest.get("support_ratio",{}).get("score",0):
                largest["support_ratio"] = dict(score=score,n=n,d=d,size=len(S),m=C.bit_count(),E=E)
            score = min((H[i]&C).bit_count() for i in bits(C)) / k
            if score > largest.get("mindeg_ratio",{}).get("score",0):
                largest["mindeg_ratio"] = dict(score=score,n=n,d=d,size=len(S),m=C.bit_count(),E=E)
    print(last,dict(counts[last]))
    print("total",sum(x["instances"] for x in counts.values()))
    for typ,values in largest.items(): print(typ,{k:v for k,v in values.items() if k!="E"})
    Path("explore.json").write_text(json.dumps(dict(counts=counts,largest=largest),indent=2))


if __name__=="__main__":
    main()

