"""Construct a colouring via a cut of the equal-degree-parity subgraph.

The cut and rounding signs need not meet any hypothesis for check() to be
sound. The theorem in solution.md gives hypotheses guaranteeing success.
"""
from explore import check, nx, Counter, random
from itertools import product


def subgraph(g):
    h=nx.Graph()
    h.add_nodes_from(g)
    h.add_edges_from((u,v) for u,v in g.edges if (g.degree(u)-g.degree(v))%2==0)
    return h


def maxcuts(h):
    """All maxima, by components, for small instances."""
    choices=[]
    for comp in nx.connected_components(h):
        verts=sorted(comp)
        edges=list(h.subgraph(comp).edges)
        opt=-1
        candidates=[]
        for i in range(1<<(len(verts)-1)):
            p={v:(i>>j)&1 for j,v in enumerate(verts)}
            val=sum(p[u]!=p[v] for u,v in edges)
            if val>opt:
                opt=val
                candidates.clear()
            if val==opt: candidates.append(p)
        choices.append(candidates+[ {v:1-c for v,c in p.items()} for p in candidates])
    for result in product(*choices):
        yield {v:c for p in result for v,c in p.items()}


def localcut(h,rng):
    p={v:rng.randrange(2) for v in h}
    order=list(h)
    change=True
    while change:
        change=False
        rng.shuffle(order)
        for v in order:
            if 2*sum(p[w]!=p[v] for w in h[v])<h.degree(v):
                p[v]=1-p[v]
                change=True
    return p


def params(g,h,p):
    order=sorted(g,key=lambda v:(g.degree(v),v))
    ix={v:i for i,v in enumerate(order)}
    prev={v:[u for u in h[v] if p[u]==p[v] and ix[u]<ix[v]] for v in g}
    ext={v:sum(p[v]!=p[u] for u in g[v] if u not in h[v]) for v in g}
    lo={v:ext[v]+h.degree(v)//2-len(prev[v]) for v in g}
    T=[v for v in g if h.degree(v)%2 and lo[v]%2==p[v]]
    return order,prev,lo,T


def trial(g,h,p,forced=None,show=False,field=None):
    order,prev,lo,T=params(g,h,p)
    if forced is None: forced={v:0 for v in T}
    assert set(forced)==set(T) and all(i in (0,1) for i in forced.values())
    E={tuple(sorted((u,v))):int(p[u]!=p[v]) for u,v in g.edges if not h.has_edge(u,v)}
    def edge(u,v): return tuple(sorted((u,v)))
    r={}
    div=Counter()
    for v in order:
        if field is None:
            x=lo[v]+((p[v]-lo[v])%2)+2*forced.get(v,0)
        else:
            a=(1-2*p[v])*field[v]
            x=lo[v]+(h.degree(v)%2+1+a)//2
            assert x%2==p[v] and (h.degree(v)+1+a)%2==0
        earlier=sorted(prev[v],key=r.get)
        t=len(earlier)
        while t and r[earlier[t-1]]>=x+2*t:
            t-=1
        r[v]=x+2*t
        for j,u in enumerate(earlier):
            red=int(j<t)
            assert (r[u]<r[v] if red else r[u]>=r[v]+2)
            E[edge(u,v)]=red
            div[v]+=2*red-1
            div[u]-=2*red-1
    f=nx.DiGraph()
    s,t=object(),object()
    f.add_nodes_from([s,t,*g])
    for a,b in h.edges:
        if p[a]==p[b]:continue
        if p[a]:a,b=b,a
        f.add_edge(a,b,capacity=1,low=0)
    for v in g:
        d=sum(p[v]!=p[u] for u in h[v])
        x=d+div[v]
        assert x%2==h.degree(v)%2
        l=x//2
        u=(x+1)//2
        if field is not None:
            # Either vertex bit is allowed, so the desired F-degree
            # is in an interval of length 1. Clip to [0,d].
            y=x+1+(1-2*p[v])*field[v]
            assert y%2==0
            l=max(0,y//2-1)
            u=min(d,y//2)
        elif v in forced:
            l=u=l+forced[v]
        if not 0<=l<=u<=d: return None
        a,b=(v,t) if p[v] else (s,v)
        f.add_edge(a,b,capacity=u-l,low=l)
    f.add_edge(t,s,capacity=h.number_of_edges()+1,low=0)
    for v in f:
        f.nodes[v]['demand']=sum(e['low'] for _,_,e in f.out_edges(v,data=True))-sum(
            e['low'] for _,_,e in f.in_edges(v,data=True))
    try:
        _,flow=nx.network_simplex(f)
    except nx.NetworkXUnfeasible:
        return None
    for u,v in h.edges:
        if p[u]!=p[v]:
            E[edge(u,v)]=flow[v][u] if p[u] else flow[u][v]
    V={v:r[v]-sum(E[edge(v,u)] for u in g[v]) for v in g}
    assert check(g,V,E)==r
    assert all(r[v]%2==p[v] for v in g)
    if show: print('p',p,'T',T,'targets',r,'vertex',V,'edge',E)
    return V,E


def centers(h,p,T):
    """Signs satisfying the robust cut criterion. Exponential, for small n."""
    T=set(T)
    odd={v for v in h if h.degree(v)%2}
    assert T<=odd
    def subsets(X):
        for a in product([0,1],repeat=len(X)):
            yield {v for v,b in zip(X,a) if b}
    bounds=[]
    for S in subsets(list(h)):
        cap=sum(1 if p[u]!=p[v] else -1 for u,v in h.edges if (u in S)!=(v in S))
        cap+=len(S&(odd-T))
        if cap<0:return
        if cap<len(S&T): bounds.append((S&T,cap))
    for plus in subsets(sorted(T)):
        if all(abs(2*len(plus&A)-len(A))<=c for A,c in bounds):
            yield {v:int(v in plus)^p[v] for v in T}


def atlas():
    stats=Counter()
    for i,g in enumerate(nx.graph_atlas_g()):
        if not g or not nx.is_connected(g): continue
        g=nx.convert_node_labels_to_integers(g)
        h=subgraph(g)
        p=next(maxcuts(h))
        T=params(g,h,p)[-1]
        O=[v for v in h if h.degree(v)%2]
        if not O: stats['even']+=1
        if trial(g,h,p) is not None: stats['zero_sign_success']+=1
        if next(centers(h,p,O),None) is not None: stats['full_center']+=1
        for j,q in enumerate(maxcuts(h)):
            b=next(centers(h,q,params(g,h,q)[-1]),None)
            if b is not None:
                assert trial(g,h,q,b) is not None
                stats['robust_first' if not j else 'robust_later']+=1
                break
        else: print('no robust cut',i,list(g.edges))
        stats['total']+=1
    print(stats)

if __name__=='__main__':
    atlas()
