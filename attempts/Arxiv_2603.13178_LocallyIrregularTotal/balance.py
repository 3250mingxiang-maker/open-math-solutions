"""Test integral centres for all maximum cuts of small graphs."""
import networkx as nx
from collections import Counter
from itertools import combinations

def centers(g):
    n=len(g)
    odds=sum(1<<v for v in g if g.degree(v)%2)
    cuts=[sum(((i>>u)^(i>>v))&1 for u,v in g.edges) for i in range(1<<n)]
    M=max(cuts)
    best=[s for s,t in enumerate(cuts) if t==M]
    for mask in range(1<<(n-1)):
        if mask & ~odds: continue
        shift=mask.bit_count()-odds.bit_count()//2
        if all(abs(2*(mask&s).bit_count()-(s&odds).bit_count()-shift)<=M-t for s,t in enumerate(cuts)):
            return mask
    return None

if __name__=='__main__':
    stats=Counter()
    for i,g in enumerate(nx.graph_atlas_g()):
        if len(g) and nx.is_connected(g) and centers(nx.convert_node_labels_to_integers(g)) is None:
            stats[len(g)]+=1
            if stats[len(g)]<=3: print('no center',i,list(g.edges))
    print(stats)
