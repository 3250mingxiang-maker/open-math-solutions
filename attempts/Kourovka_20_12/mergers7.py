"""The four required mergers in the local branch of indices 2 and 3.
Check the formal lifts and enumerate their disjoint four-element subfamilies.
"""
if not __debug__: raise RuntimeError('assertions required')
from cover7 import B,E,red,inv,product,combinations,defaultdict,Counter

def opportunities(i):
    assert i in (1,2,3)
    edges=[(0,2),{1:(0,3),2:(1,2),3:(1,3)}[i]]
    sites=[]
    events=[]
    for j,(k,l) in enumerate(edges):
        f=inv(B[l])+B[k]
        X=inv(B[k])+B[1-k]
        Y=red(inv(B[k])+B[l])
        W=defaultdict(list)
        for a,b,t in product(range(2),range(4),range(2)):
            W[red(E[a]+B[b]+(f if t else ()))].append((a,b,t))
        assert len(W)==12 and len({red(b+c) for b,c in product(B,[(),f])})==7
        assert Counter(map(len,W.values()))=={1:9,2:2,3:1}
        assert set(W[()])=={(0,0,0),(1,1,0),(k,l,1)}
        assert set(W[inv(X)])=={(1-k,k,0),(1-k,l,1)}
        assert set(W[f])=={(0,0,1),(1,1,1)}
        singles={w:T[0][0] for w,T in W.items() if len(T)==1}
        s,t=red(X+inv(Y)),red(inv(X)+Y)
        assert singles[s]!=singles[t] and W[s][0][2]!=W[t][0][2]
        if j==0:
            assert all(w in W and w not in [f,inv(X)] for w in
                       [*B,*[red((-1,)+B[h]) for h in (2,3)]])
        events.append(((j,s),(j,t)))
        sites.append(singles)
    events.extend(((0,s),(1,t)) for s,t in product(*sites) if sites[0][s]!=sites[1][t])
    assert len(events)==(42 if i==1 else 43)
    assert len({red(inv(t)+s) for (_,s),(_,t) in events[2:]})==len(events)-2
    return events

def disjoint(i):
    events=opportunities(i)
    nodes=sorted({node for pair in events for node in pair})
    assert len(nodes)==18
    masks=[sum(1<<nodes.index(node) for node in pair) for pair in events]
    for a,b,c,d in combinations(range(len(events)),4):
        if (masks[a]|masks[b]|masks[c]|masks[d]).bit_count()==8:
            yield a,b,c,d

def counts(i):
    return Counter(int(a<2)+int(b<2) for a,b,c,d in disjoint(i))

if __name__=='__main__':
    for i in [2,3]:
        print(i,len(opportunities(i)),dict(counts(i)))
