"""The 60 odd Sylow pairs and six S4/U choices at an A5 position."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
from pathlib import Path
import json

from a5_fiber import A, G, U, V, W, conj, cycle, even, identity, mul


def transform(g,pair):
    return tuple(conj(g,h) for h in pair)


def eligible(pair):
    h,k=pair
    return frozenset(x for x in U if x!=identity and conj(x,h)==h and conj(x,k)==k)


def kind(pair):
    h,k=pair
    if all(g[4]==4 for g in h):
        return 2
    return int(bool(eligible(pair)))


def choices(left,right,cell):
    return [z for z in cell if all(conj(z,q)!=p for p,q in zip(left,right))]


def profile(left,right,cell):
    good=choices(left,right,cell)
    def colors(p,q):
        return len({frozenset(mul(mul(u,z),v) for u,v in product(p,q)) for z in good})
    return (len(good),*(colors(p,q) for p,q in zip(left,right)))


def experiment():
    P=sorted({conj(g,V) for g in A},key=sorted)
    Q=sorted({conj(g,W) for g in A},key=sorted)
    pairs=list(product(P,Q))
    S=sorted(g for g in G if g[4]==4)
    cosets={frozenset(mul(g,u) for u in U) for g in S}
    assert len(S)==24 and len(cosets)==6 and set.union(*map(set,cosets))==set(S)
    assert (len(P),len(Q),len(pairs))==(10,6,60)
    beta={}
    counts=[]
    for t in range(3):
        row=[p for p in pairs if kind(p)==t]
        assert row
        base=(V,W) if t==1 else row[0]
        assert base in row and {transform(g,base) for g in S}==set(row)
        for pair in row:
            b,={int(not even(g)) for g in S if transform(g,base)==pair}
            beta[pair]=b
            assert len(eligible(pair))==int(t==1)
        counts.append([len(row),sum(beta[pair] for pair in row)])
    assert counts==[[24,12],[12,6],[24,12]]
    assert {g for g in S if transform(g,(V,W))==(V,W)}==eligible((V,W))|{identity}
    ct=Counter()
    sizes=Counter()
    bytype=Counter()
    for l,r in product(pairs,repeat=2):
        blocked=0
        for c in cosets:
            g=min(c)
            rr=transform(g,r)
            pred=(kind(l)==kind(r)==1 and eligible(l)==eligible(rr)
                  and beta[l]!=beta[r]^int(not even(g)))
            n=len(choices(l,r,c))
            assert (n==0)==pred
            sizes[n]+=1
            blocked+=int(not n)
        assert blocked==int(kind(l)==kind(r)==1)
        ct[blocked]+=1
        if beta[l]==beta[r]^int(kind(r)==0):
            pr=profile(l,r,U)
            assert pr[0]>=2
            bytype[(kind(l),kind(r),*pr)]+=1
    tests=[[*k,v] for k,v in sorted(bytype.items())]
    assert sum(sizes.values())==21600 and sizes[0]==144 and ct=={0:3456,1:144}
    assert sum(bytype.values())==1800
    return dict(orbits=counts,blocked=[ct[0],ct[1]],counts=[sizes[i] for i in range(5)],tests=tests)


if __name__=="__main__":
    data=experiment()
    print("Cell survivors",data["counts"],"blocked cells per pair",data["blocked"])
    print("Corrected parities",sum(r[-1] for r in data["tests"]),"pairs",len(data["tests"]),"profiles")
    Path("a5_tokens.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
