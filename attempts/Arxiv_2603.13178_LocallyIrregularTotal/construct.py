"""Apply the modulo-four cut criterion to a concrete graph.

For practicality this version computes a maximum cut by exhaustive search
inside each component. Graph vertices must be comparable.
"""
from flow import nx, subgraph, maxcuts, params, trial, check, Counter, random
from residue import instance,find


def construct(g,verbose=False):
    h=subgraph(g)
    p=next(maxcuts(h))
    order,prev,lo,T=params(g,h,p)
    field={}
    for comp in nx.connected_components(h):
        labels=sorted(comp)
        hh=nx.relabel_nodes(h.subgraph(comp),{v:i for i,v in enumerate(labels)},copy=True)
        mask=sum(p[v]<<i for i,v in enumerate(labels))
        seq,cap=instance(hh,mask)
        residues=[(1-2*p[v])*(2*(p[v]-lo[v])-1-h.degree(v)%2)%4 for v in labels]
        partial=find(seq,cap,residues)
        if partial is None:
            return None
        for i,v in enumerate(labels):
            assert partial[i]%4==residues[i]
            field[v]=partial[i]
        for s in range(1<<len(labels)):
            S={v for i,v in enumerate(labels) if s>>i&1}
            margin=sum(1 if p[v]!=p[u] else -1 for v in S for u in h[v] if u not in S)
            assert abs(sum(field[v] for v in S))<=margin+len(S)
    sol=trial(g,h,p,field=field,show=verbose)
    assert sol is not None
    check(g,*sol)
    return sol


def tests():
    count=Counter()
    for i,g in enumerate(nx.graph_atlas_g()):
        if not g or not nx.is_connected(g):continue
        assert construct(g) is not None,i
        count['atlas']+=1
    rng=random.Random(313178)
    for n in (8,9,10):
        for i in range(100):
            g=nx.gnp_random_graph(n,rng.random(),seed=rng)
            # Also make the entire test graph occur as one parity layer.
            assert construct(g) is not None
            count['random']+=1
            base=list(g)
            for v in base:
                if g.degree(v)%2:
                    g.add_edge(v,len(g))
            assert all(g.degree(v)%2==0 for v in base)
            assert construct(g) is not None
            count['embedded']+=1
    for i in (5452,10987):
        g=nx.from_graph6_bytes(open('graph8.g6','rb').readlines()[i].strip())
        for v in range(8):
            if g.degree(v)%2:
                g.add_edge(v,len(g))
        assert construct(g) is not None
        count['no integral center']+=1
    print(count)

if __name__=='__main__':
    tests()
