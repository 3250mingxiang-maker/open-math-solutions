"""All first grids for (3,5,r). Only exact, non-single fibers are listed.

A cell is (row,middle). The calculation assumes the three forced double
supports, no four/six-cycle in the incidence graph and W <= 5 (sec. 172).
All computations below use finite sets, integers and equality propagation.
"""
if not __debug__:raise RuntimeError("assertions required")
import itertools as it
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import json
R=range(3)
B=range(5)
CELLS=set(it.product(R,B))
ROWPAIRS=tuple(it.combinations(R,2))

def valid(es):
    used=[z for e in es for z in e]
    if len(set(used))!=len(used):return False
    cols=[{j for i,j in e} for e in es]
    if any(len(x&y)>=2 for x,y in it.combinations(cols,2)):return False
    return not any(x&y and y&z and z&x and not x&y&z for x,y,z in it.combinations(cols,3))

def canonical(es):
    # For a fixed row and fiber order, rename columns by first appearance.
    best=None
    for p in it.permutations(R):
        f=lambda e:tuple(i for i,j in e)
        moved=[tuple(sorted((p[i],j) for i,j in e)) for e in es]
        groups=[list(g) for _,g in it.groupby(sorted(moved,key=f),f)]
        for choice in it.product(*(it.permutations(g) for g in groups)):
            seen={}
            q=tuple(tuple((i,seen.setdefault(j,len(seen))) for i,j in e) for ls in choice for e in ls)
            if best is None or q<best:best=q
    return best

def label(es):return ' '.join(''.join(str(i)+str(j) for i,j in e) for e in es)

@lru_cache(None)
def universe():
    def choices(rows):
        return [tuple(zip(rows,p)) for p in it.permutations(B,len(rows))]
    fixed=set()
    for marks in it.product(*map(choices,ROWPAIRS)):
        if valid(marks):fixed.add(canonical(marks))
    assert len(fixed)==7
    ds=sum(map(choices,ROWPAIRS),[])
    rooms=[()]+[(d,) for d in ds+choices(R)]+list(it.combinations(ds,2))
    return sorted({canonical(f+e) for f in fixed for e in rooms if valid(f+e)})

def forest(es):
    for n in range(1,len(es)+1):
        for edges in it.combinations(es,n):
            if len({j for e in edges for i,j in e})<=sum(len(e)-1 for e in edges):return False
    return True

def free(es):
    return [sorted(set(B)-{j for e in es for i,j in e if i==u}) for u in R]

def distinct(es):
    return all(len(set(s)&set(t))<2 for s,t in it.combinations(free(es),2))

def ball(depth):
    # Tokens x denote products of row letters and their inverses.
    # We enumerate the ball about the row 1 using free cancellation only.
    X={(-i,) for i in (1,2,3)}
    for _ in range(depth):
        X|={w+(i,-j) for w in X for i in (1,2,3) if -i!=w[-1] for j in (1,2,3) if i!=j}
    return sorted(X,key=lambda w:(len(w),w))

def incidence(es,depth):
    # The three layers have different token types. Only equalities forced
    # by the grid, right multiplication and right cancellation are merged.
    X=ball(depth)
    nodes={};arrows=set()
    def index(layer,w):return nodes.setdefault((layer,w),len(nodes))
    grid={};rows={}
    for k,x in enumerate(X):
        u=index(0,x)
        for i in R:
            t=x[:-1] if x[-1]==-i-1 else x+(i+1,)
            v=index(1,t);arrows.add((u,i,v))
            rows[k,i]=v
            for j in B:
                z=index(2,(t,j));arrows.add((v,j+3,z))
                grid[k,i,j]=z
    rep=list(range(len(nodes)))
    def root(a):
        while rep[a]!=a:
            rep[a]=rep[rep[a]]
            a=rep[a]
        return a
    def join(a,b):
        x,y=sorted((root(a),root(b)))
        if x==y:return False
        rep[y]=x
        return True
    for k in range(len(X)):
        for e in es:
            a,*others=[grid[k,i,j] for i,j in e]
            for b in others:join(a,b)
    while True:
        changed=False;out={};back={}
        for a,i,b in sorted(arrows):
            changed|=join(b,out.setdefault((root(a),i),b))
            changed|=join(a,back.setdefault((root(b),i),a))
        if not changed:break
    D={(k,i,j):root(t) for (k,i,j),t in grid.items()}
    return X,D,{k for (k,i),v in rows.items() if root(v)==root(nodes[1,()])}

def test(es,depth):
    X,L,through=incidence(es,depth)
    U=sorted(CELLS-set(it.chain.from_iterable(es)))
    M=[e[0] for e in es]
    for k in range(len(X)):
        if len({L[k,i,j] for i,j in M+U})<len(M)+len(U):return 'collapse',[k]
    goal={L[X.index((-1,)),0,j] for j in B}
    assert X.index((-1,)) in through
    allx=set(range(len(X)))
    def row(Y):
        cover=goal|{L[k,i,j] for k in Y for i,j in U}
        return {k for k in Y if all(L[k,i,j] in cover for i,j in M)}
    def dual(Y):
        who=defaultdict(set)
        for k in Y:
            for i,j in CELLS:who[L[k,i,j]].add((i,j))
        return {k for k in Y if all(sum(len(who[L[k,i,j]])==1 for j in B)<2 for i in R)}
    for name,fn in [('row',row),('dual',dual)]:
        if name=='dual' and not distinct(es):continue
        def close(Y):
            while Y:
                nxt=fn(Y)
                if nxt==Y:break
                Y=nxt
            return Y if (name!='row' or Y&through) else set()
        Y=close(allx)
        if not Y:continue
        for k in sorted(Y,reverse=True):
            if k in Y:Y=close(Y-{k}) or Y
        assert fn(Y)==Y and (name!='row' or Y&through)
        return name,sorted(Y)

def catalog():
    data=[]
    for k,es in enumerate(universe()):
        if forest(es):
            assert len(es)<=4
            code=['forest',0,[]]
        elif k==77:
            assert label(es)=='0011 0122 0324 1223 1421'
            code=['square',0,[]]
        else:
            for depth in range(4):
                ans=test(es,depth)
                if ans:
                    code=[ans[0],depth,ans[1]]
                    break
            else:
                code=['cycle',0,[]]
        data.append([label(es),*code])
    return data

if __name__=='__main__':
    data=catalog()
    print(len(data),Counter(e[1] for e in data))
    print('surviving circuits',[(k,e[0]) for k,e in enumerate(data) if e[1]=='cycle'])
    Path(__file__).with_name('five-grids.json').write_text('[\n'+',\n'.join(json.dumps(e) for e in data)+'\n]\n',encoding='ascii',newline='\n')


