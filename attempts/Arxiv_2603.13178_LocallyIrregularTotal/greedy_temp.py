"""Test elimination rules for stronger sufficient conditions."""
from explore import *
from functools import lru_cache
def peel(g,mode=0):
    n=len(g)
    N=[sum(1<<w for w in g[v]) for v in range(n)]
    full=(1<<n)-1
    @lru_cache(None)
    def go(rem,red,br,bb):
        if not rem: return ()
        def potential(i,c):
            opp=(red if not c else full^red^rem)
            return (N[i] & ~opp).bit_count()+1
        opts=[]
        for c,blocked in enumerate((bb,br)):
            if rem==full and c: continue
            for v in range(n):
                if not rem>>v&1 or blocked>>v&1:continue
                p=potential(v,c)
                region=rem if mode==0 else rem & N[v]
                if any(p<potential(i,c) for i in range(n) if region>>i&1): continue
                opts.append((p,(N[v]&rem).bit_count(),v,c))
        for p,_,v,c in sorted(opts,reverse=True)[:1]:
            left=rem^(1<<v)
            hit=sum(1<<i for i in range(n) if N[v]>>i&1 and left>>i&1 and potential(i,c)==p)
            b1=(br|hit if c else br & ~N[v])&left
            b0=(bb|hit if not c else bb & ~N[v])&left
            sol=go(left,red | c<<v,b1,b0)
            if sol is not None: return ((v,c),)+sol
        return None
    sol=go(full,0,0,0)
    if sol is not None:
        v=dict(sol)
        es={}
        for u,c in sol:
            for w in g[u]: es.setdefault(tuple(sorted((u,w))),c)
        check(g,v,es)
    return sol


