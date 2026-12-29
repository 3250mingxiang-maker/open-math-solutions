from balance import *
from itertools import permutations
def game(g,p,order,first=False):
    n=len(g)
    k=[(i,j) for j,v in enumerate(order) for i,u in enumerate(order[:j])
       if g.has_edge(u,v) and not ((p>>u ^ p>>v)&1)]
    masks=list(range(1,1<<n))
    slack=[sum((-1 if (i,j) in k else 1) for j,v in enumerate(order) for i,u in enumerate(order[:j])
               if g.has_edge(u,v) and (m>>i ^ m>>j)&1) for m in masks]
    data=[]
    for j,v in enumerate(order):
        if first and g.degree(v)%2: data.append((1,j,None))
        for a,b in k:
            if b==j: data.append((0,a,b))
        if not first and g.degree(v)%2: data.append((1,j,None))
    odds=sum(1<<i for i,v in enumerate(order) if g.degree(v)%2)
    slack=[s+(m&odds).bit_count() for m,s in zip(masks,slack)]
    slack=slack+slack
    def recurse(t,slack):
        if min(slack)<0: return False
        if t==len(data): return True
        b,i,j=data[t]
        # For each set an assigned sign either loses or saves 2 units of slack.
        if b: delta=[m>>i&1 for m in masks]
        else: delta=[(m>>i&1)-(m>>j&1) for m in masks]
        delta=delta+[-x for x in delta]
        def branch(sign):
            return recurse(t+1,[s+sign*x+(-abs(x) if b else abs(x)) for s,x in zip(slack,delta)])
        return (branch(1) or branch(-1)) if b else (branch(1) and branch(-1))
    return recurse(0,slack)

if __name__=='__main__':
    for index in [207,1081,1173,1186]:
        g=nx.convert_node_labels_to_integers(nx.graph_atlas(index)); n=len(g)
        p=max(range(1<<n),key=lambda m:sum(((m>>u)^(m>>v))&1 for u,v in g.edges))
        import random
        rng=random.Random(123)
        for first in [False,True]:
            for i in range(50):
                order=rng.sample(range(n),n)
                if not game(g,p,order,first):
                    print(index,p,'fail',order,first,flush=True);break
            else:print(index,p,'ok',first,flush=True)
