"""Direct patch search with physical vertex coordinates and exact pattern lists."""
from obstruction import *
from time import monotonic
def ball(n):
    return [(x,y) for x in range(-n,n+1)for y in range(-n,n+1) if abs(x+y)<=n]
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def radius(x,y):return max(abs(x),abs(y),abs(x+y))
def expand(P):return {(x+i,y+j)for x,y in P for i,j in [(0,0),*dirs]}
def offset(t):return 2*t[0]+t[1],t[1]
def seq(P):
    todo=set(P);prior=set();out=[]
    while todo:
        def rank(p):
            n=sum(q in prior for q in expand({p}))
            return (n,-radius(*p),-p[0],-p[1])
        p=max(todo,key=rank)
        out.append(p);prior.add(p);todo.remove(p)
    return out
def read_core(C,r=1):
    reps={int(s.split()[0]) for s in Path(f'core{C}_{r}.txt').read_text().splitlines()}
    return reps,list(expanded({w:1 for w in reps}))
def setup(C,layer=1):
    reps,V=read_core(C,layer)
    layers=[{}]*layer+[set(V)]
    for q in range(layer+1,11):
        if not Path(f'core{C}_{q}.txt').exists():break
        layers.append(set(read_core(C,q)[1]))
        if not layers[-1]:break
    # A site's view is used literally, in brick coordinates of its reference patch.
    # incoming[j] projects the jth neighbor onto this site's G.
    proj=[make_proj(translate(G,offset(d)),G) for d in dirs]
    incoming=[[f(w) for w in V] for f in proj]
    masks=[f((1<<54)-1)for f in proj]
    by=[defaultdict(list) for d in dirs]
    for j,M in enumerate(masks):
        for t,w in enumerate(V):by[j][w&M].append(t)
    first=[i for i,w in enumerate(V)if w in reps]
    def search(P,reduce=False,cap=2000000,depth=None):
        P=seq(P);n=len(P);ids={p:i for i,p in enumerate(P)}
        prior=[[(j,ids[x+u,y+v])for j,(u,v)in enumerate(dirs) if ids.get((x+u,y+v),n)<i] for i,(x,y)in enumerate(P)]
        X=[None]*n; counts=[0]*n
        visited=0
        assert all(prior[1:])
        allow=[layers[min(len(layers)-1,depth[p])] if depth else None for p in P]
        def dfs(i):
            nonlocal visited
            if i==n:return True
            if visited>cap:raise RuntimeError('limit')
            if not i:Z=first if reduce else range(len(V))
            else:
                Z=min((by[j].get(incoming[j][X[t]],()) for j,t in prior[i]),key=len)
            for s in Z:
                w=V[s]
                if depth and w not in allow[i]:continue
                if any(w&masks[j]!=incoming[j][X[t]]for j,t in prior[i]):continue
                X[i]=s;counts[i]+=1;visited+=1
                if dfs(i+1):return True
            return False
        try:ok=dfs(0)
        except RuntimeError:ok=None
        return ok,visited,max((i+1 for i,c in enumerate(counts)if c),default=0)
    return search
if __name__=='__main__':
    C=int(sys.argv[1])
    S=setup(C)
    for r in range(1,9):
        t=monotonic()
        result=S(ball(r),True,200000)
        print('r',r,'area',len(ball(r+1)),result,'sec',round(monotonic()-t,3),flush=True)
        if result[0] is False:break
    for a,b in [(2,10),(3,8),(4,6),(5,6),(6,6),(7,7),(8,8)]:
        P=[(x-a//2,y-b//2) for x in range(a)for y in range(b)]
        t=monotonic();result=S(P,False,250000)
        print(a,b,'area',len(expand(P)),result,'sec',round(monotonic()-t,3),flush=True)
