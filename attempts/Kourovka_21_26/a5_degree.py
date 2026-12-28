"""Sylow 2-stabilizers on 15 cosets of S5, testing an auxiliary comparison."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import json

from a5_fiber import G, P, U, identity, cycle, mul


def cosets():
    def name(x):
        return min(mul(x,p) for p in P)
    points=sorted({name(x) for x in G})
    assert len(points)==15
    action={p:tuple(points.index(name(mul(p,x))) for x in points) for p in P}
    assert len(set(action.values()))==8
    labels=[]
    for j in range(len(points)):
        k=sum(a[j]==j for a in action.values())
        inner=sum(action[p][j]==j for p in U)
        assert (k,inner) in [(1,1),(2,1),(4,4),(8,4)]
        labels.append({1:"A",2:"B",4:"C",8:"U"}[k])
    assert Counter(labels)=={"A":8,"B":4,"C":2,"U":1}
    return action,labels


def subgroup_masks(ops):
    """Grow all subgroups of a 2-group by normal extensions of index two."""
    n=len(ops)
    index={e:i for i,e in enumerate(ops)}
    table=[[index[tuple(y[a] for a in x)] for y in ops] for x in ops]
    inv=[r.index(0) for r in table]
    pairs=[[1<<table[table[i][k]][inv[i]] for k in range(n)] for i in range(n)]
    queue=[(1,[0])]
    done={1}
    for mask,elements in queue:
        yield mask
        if len(elements)==n:continue
        for i in range(1,n):
            if mask>>i&1 or not mask>>table[i][i]&1: continue
            if not all(pairs[i][k]&mask for k in elements): continue
            new=[table[i][k] for k in elements]
            u=mask+sum(1<<j for j in new)
            if u in done:continue
            assert u.bit_count()==2*len(elements)
            queue.append((u,elements+new))
            done.add(u)


def pairs(action,labels):
    ps=sorted(P)
    assert ps[0]==identity
    ops=[(0,1)+tuple(a+2 for a in action[x])+tuple(17+a for a in action[y])
         for x,y in product(ps,repeat=2)]
    ops += [(1,0)+tuple(17+a for a in action[x])+tuple(2+a for a in action[y])
            for x,y in product(ps,repeat=2)]
    # Words are unordered only for recording their ambient orbit.
    supports={}
    for i,j in product(range(15),repeat=2):
        key="".join(sorted([labels[i],labels[j]]))
        mask=sum(1<<k for k,g in enumerate(ops)
                 if g[2+i]==(2+i if g[0]==0 else 17+j)
                 and g[17+j]==(17+j if g[1] else 2+i))
        supports.setdefault(key,[]).append(mask)
    hist=Counter()
    more=Counter()
    alltypes=sorted(supports)
    assert alltypes==["AA","AB","AC","AU","BB","BC","BU","CC","CU","UU"]
    for H in subgroup_masks(ops):
        a={key:min((H&x).bit_count() for x in masks) for key,masks in supports.items()}
        b=min(a[k] for k in ["AC","AU","BC","BU","CC","CU","UU"])
        assert a["AA"]<=b and a["AB"]<=b
        assert a["AC"]<=min(a[name] for name in ["AU","BU","CU","UU","CC"])
        more[H.bit_count(),*(a[name] for name in alltypes)]+=1
        hist[H.bit_count(),a["AA"],a["AB"],a["BB"],b]+=1
    assert sum(hist.values())==576
    return [[*x,c] for x,c in sorted(hist.items())],[[*x,c] for x,c in sorted(more.items())]


def four(action,labels):
    s=cycle(1,2)
    z=mul(s,cycle(3,4))
    assert s in P and s not in U and z in U and all(mul(z,g)==mul(g,z) for g in P)
    one=tuple(range(4))
    gens=[(one,[s]+[identity]*3),(one,[z,z,identity,identity]),(one,[identity,z,z,identity])]
    for ix in [(1,0,2,3),(2,3,0,1)]:
        gens.append((ix,[identity]*4))
    moves=[(perm,[action[q] for q in gg]) for perm,gg in gens]
    seen=set()
    hist=Counter()
    for w in product(range(15),repeat=4):
        if w in seen:
            continue
        orbit=[w]
        seen.add(w)
        for v in orbit:
            for ix,act in moves:
                u=tuple(act[i][v[ix[i]]] for i in range(4))
                if u not in seen:
                    seen.add(u)
                    orbit.append(u)
        word="".join(sorted(labels[t] for t in w))
        assert 1024%len(orbit)==0
        hist[word,1024//len(orbit)]+=1
    assert len(seen)==15**4
    assert sum(hist.values())==252
    assert {(k,v) for k,v in hist.items() if k[1]==1}=={(("AAAB",1),2),(("AAAC",1),2)}
    return [[*x,c] for x,c in sorted(hist.items())]


def join(hist):
    out=Counter()
    for a,ca in hist.items():
        out[2*a*a]+=ca
        out[a*a]+=comb(ca,2)
        for b,cb in hist.items():
            if b<a:
                out[a*b]+=ca*cb
    return +out


def main():
    action,labels=cosets()
    p,m=pairs(action,labels)
    g=four(action,labels)
    print("Subgroups in degree two",sum(z[-1] for z in p),"profiles",len(p))
    print("Degree-four orbits",sum(x[-1] for x in g),"rows",len(g))
    summary=[]
    for alphabet in ["AB","ABC","ABCU"]:
        hist=Counter()
        for w,h,c in g:
            if set(w)<=set(alphabet):
                hist[h]+=c
        for j in range(3):
            n=4<<j
            row=[alphabet,n,min(hist),hist[min(hist)],sum(hist.values())]
            summary.append(row)
            print("Orbit tests",row)
            if j<2:
                hist=join(hist)
        assert row[2]==(2 if alphabet=="AB" else 1)
    out={"pairs":p,"details":m,"four":g,"joins":summary}
    Path("a5_degree.json").write_text(json.dumps(out,separators=(",",":")).replace("],[","],\n[")+"\n",
                                      encoding="utf-8")


if __name__=="__main__":
    main()
