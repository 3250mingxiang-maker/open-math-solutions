"""Targeted regular examples beyond the proven order and degree ranges.

Join two dense blocks with degree-preserving switches making a diamond.
Optionally scramble the interiors by switches that keep the diamond intact.
"""
from explore import graph_data, conflicts, peel, bits, literal_check, core_components, color
import networkx as nx
from collections import Counter
from random import Random


def switched(parts, size, noise, seed):
    rng = Random(seed)
    n = parts * size
    block = nx.complete_multipartite_graph(*([size]*parts))
    G = nx.disjoint_union(block, block)
    ports = {0, size, n, n+size}
    used = set(ports)
    for u,v in [(0,n), (0,n+size), (size,n)]:
        # Take two internal edges to fresh common neighbours and replace
        # them by two cross-links. All port edges stay in the graph.
        w = rng.choice([x for x in range(2*size,n) if x not in used])
        z = rng.choice([x for x in range(n+2*size,2*n) if x not in used])
        used.update((w,z))
        G.remove_edge(u,w)
        G.remove_edge(v,z)
        G.add_edge(u,v)
        G.add_edge(w,z)
    for offset in [0,n]:
        local = [i for i in range(offset, offset+n) if i not in ports]
        # Each successful switch exchanges two present and two absent edges.
        for _ in range(noise*n):
            a,b,c,d = rng.sample(local,4)
            if b in G[a] and d in G[c] and c not in G[a] and d not in G[b]:
                G.remove_edge(a,b)
                G.remove_edge(c,d)
                G.add_edge(a,c)
                G.add_edge(b,d)
    assert all(len(G[v]) == (parts-1)*size for v in G)
    assert all(v in G[u] for u,v in [(0,size),(n,n+size),(0,n),(0,n+size),(size,n)])
    return G


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    totals = Counter()
    smallest = None
    for parts in range(4,9):
        for size in range(3,12):
            if not 19 <= (parts-1)*size <= 36:
                continue
            for noise in (0,5,40):
                seed = 260606831 + 1000*parts+100*size+noise
                G = switched(parts,size,noise,seed)
                n,d,A,E = graph_data(G)
                K = d*(d+1)//2
                assert n>2*(d+1) and len(E)>2*K and d>=19
                H = conflicts(n,A,E)
                core, order = peel(H,K)
                labels = color(H,core,order)
                if max(labels)>=K:
                    raise RuntimeError(("needs exact search",parts,size,noise,seed))
                literal_check(G,E,labels,K,H)
                sizes = [C.bit_count() for C in core_components(H,core)]
                totals['instances'] += 1
                totals['nonempty_core'] += bool(core)
                totals['combined_core_over_2K'] += core.bit_count()>2*K
                totals['component_over_2K'] += max(sizes,default=0)>2*K
                if max(sizes,default=0)>2*K:
                    # Check that no edge joining blocks belongs to this core.
                    assert all((E[i][0]<n//2)==(E[i][1]<n//2) for i in bits(core))
                    data = (d,n,len(E),K,parts,size,noise,seed,max(sizes),max(labels)+1)
                    smallest = data if smallest is None else min(smallest,data)
        print("through",parts,"parts",dict(totals),flush=True)
    print("smallest (d,n,m,K,parts,size,noise,seed,largest_component,used)",smallest)
    print("PASS",dict(totals))


if __name__ == "__main__":
    main()
