"""Seeded dense, near-regular, multipartite, and sparse stress tests."""
import json, random
from flow import *

def cases(rng):
    for n in (12,16,20,24,32,40,48,64):
        for p in (0.15,0.35,0.5,0.75,0.9):
            for j in range(4):
                yield 'random',nx.gnp_random_graph(n,p,seed=rng)
        for d in (4,5,7,n//2,n-3,n-2):
            g=(nx.complement(nx.random_regular_graph(n-1-d,n,seed=rng))
               if d>(n-1)//2 else nx.random_regular_graph(d,n,seed=rng))
            yield 'regular',g.copy()
            g.remove_edge(*rng.choice(list(g.edges)))
            yield 'one_deleted',g.copy()
            for j in range(n//4):
                a,b=rng.sample(range(n),2)
                if g.has_edge(a,b):g.remove_edge(a,b)
                else:g.add_edge(a,b)
            yield 'perturbed',g.copy()
        yield 'multipartite',nx.complete_multipartite_graph(n//4-1,n//4,n//4,n//4+1)
        yield 'clique',nx.complete_graph(n)
        # Cliques sharing an edge, with a matching between two sets of private vertices
        g=nx.complete_graph(n//2+1)
        g.add_edges_from(nx.complete_graph([0,1]+list(range(n//2+1,n))).edges)
        g.add_edges_from((i,i+n//2-1) for i in range(2,n//2+1))
        yield 'clique_pair',g
        yield 'cycle_power',nx.power(nx.cycle_graph(n),n//4)
        yield 'wheel',nx.wheel_graph(n)
        yield 'line',nx.convert_node_labels_to_integers(nx.line_graph(nx.gnp_random_graph(n,.12,seed=rng)))
    for k in range(2,11):
        for cut in (0,1,2):
            g=nx.Graph()
            for j in range(k):
                g.add_edges_from((u+6*j,v+6*j) for u,v in nx.complete_graph(6).edges if (u,v)!=(0,1))
                g.add_edge(6*j+1,6*((j+1)%k))
            for j in range(cut):
                g.remove_edge(6*j+2,6*j+3)
            yield 'blocks',g

def main():
    rng=random.Random(260313178)
    how=random.Random(617)
    stats=Counter()
    families=Counter()
    sizes=[]
    with open('structured.jsonl','w',encoding='ascii') as out:
        for i,(kind,g) in enumerate(cases(rng)):
            g=nx.convert_node_labels_to_integers(g,ordering='default')
            assert list(g)==list(range(len(g)))
            h=subgraph(g)
            result=None
            for j in range(80):
                p=localcut(h,how)
                T=params(g,h,p)[-1]
                # Try a random binary rounding, then the opposite.
                signs={v:how.randrange(2) for v in T}
                for z in [{v:0 for v in T},{v:1 for v in T},signs,{v:1-b for v,b in signs.items()}]:
                    result=trial(g,h,p,z)
                    if result is not None:break
                if result is not None:break
            if result is None:
                from explore import solve
                result=solve(g,limit=25000)
                assert result is not None
                stats['sat']+=1
            else: stats['flow']+=1
            a,b=result
            check(g,a,b)
            sizes.append((len(g),g.number_of_edges()))
            families[kind]+=1
            g6=nx.to_graph6_bytes(g,header=False).strip()
            assert set(nx.from_graph6_bytes(g6).edges)==set(b)
            out.write(json.dumps([kind,g6.decode('ascii'),
                       ''.join(str(a[v]) for v in range(len(g))),
                       ''.join(str(b[e]) for e in sorted(b))])+'\n')
            if (i+1)%50==0: print(i+1,stats,flush=True)
    print('total',sum(stats.values()),stats,families)
    print('largest order',max(sizes),'most edges',max(sizes,key=lambda e:e[1]))

def replay():
    i=0
    for line in open('structured.jsonl',encoding='ascii'):
        kind,s,a,b=json.loads(line)
        g=nx.from_graph6_bytes(s.encode('ascii'))
        assert len(a)==len(g) and len(b)==g.number_of_edges()
        check(g,dict(enumerate(map(int,a))),dict(zip(sorted(g.edges),map(int,b))))
        i+=1
    print('replayed',i)

if __name__=='__main__':
    main()
    replay()
