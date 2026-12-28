"""Explicit palettes and parity tests for normal sign codes on A5 powers."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from a5_fiber import A, G, P, U, V, W, cycle, mul, conj, even


def palettes():
    # Use literal Sylow pairs and all double cosets in S5.
    def shifted(cell):
        return [cell, {mul(s,z) for z in cell}]
    def inner(g):
        return {mul(x,mul(g,y)) for x,y in product(U,repeat=2)}
    s = cycle(1,2)
    a = mul(cycle(2,3),cycle(4,5))
    cells = [shifted(U),shifted((A & {g for g in G if g[4]==4}) - U),
             shifted(inner(a)),shifted(inner(conj_element(s,a))),shifted(inner(cycle(3,4,5)))]
    assert [len(v) for v,w in cells]==[4,8,16,16,16]
    assert set().union(*(x for pair in cells for x in pair))==set(G)
    def get(Q):
        L = sorted({conj(g,Q) for g in A},key=sorted)
        for B,C in product(L,repeat=2):
            labels = {}
            for z in G:
                if z in labels:
                    continue
                block = {mul(x,mul(z,y)) for x,y in product(B,C)}
                good = len(block)==len(Q)**2
                assert good == (conj(z,C)!=B)
                assert len({even(x) for x in block})==1
                labels.update((x,z if good else None) for x in block)
            fixed = all(g[4]==4 for g in B|C)
            assert sum(y is not None for y in set(labels.values()))==(12 if Q==V else 4)
            yield fixed,labels
    stats = Counter()
    for (hard,L),(_,M) in product(get(V),get(W)):
        def check(a):
            ok = [g for g in a if L[g] and M[g]]
            return len(ok),{L[g] for g in ok},{M[g] for g in ok}
        rows = [[check(v) for v in pair] for pair in cells]
        def variants(i):
            a,b = rows[i]
            return min(a[0],b[0]), min(len(a[1]),len(b[1])),min(len(a[2]),len(b[2]))
        (a,b),(c,d) = rows[:2]
        assert len(a[1]|b[1])>=2 and len(a[2]|b[2])>=2 and max(a[0],b[0])>=2
        if hard:
            assert len(a[1])==len(b[1])==len(c[1])==len(d[1])==1
        else:
            assert max(len(a[1]),len(b[1]))>=2 and min(len(c[1]),len(d[1]))>=2
        assert variants(1)[0]>=2 and variants(1)[2]>=2
        for k in range(2,5):
            n,r,t = variants(k)
            assert r>=4 and t==2 and n>=8
        common = min(len(rows[2][j][1]&rows[3][j][1]) for j in range(2))
        assert common>=2
        stats[hard,common,max(len(a[1]),len(b[1])),max(len(a[2]),len(b[2]))]+=1
    assert sum(stats.values())==3600 and sum(v for k,v in stats.items() if k[0])==576
    return [[int(h),r,s,t,c] for (h,r,s,t),c in sorted(stats.items())]


def conj_element(g,x):
    assert mul(g,g)==cycle()
    return mul(g,mul(x,g))



def upper(r):
    # The image of the k-th basis vector is itself plus earlier vectors.
    for b in product(*(range(1<<k,2<<k) for k in range(r))):
        images = [0]
        for x in b:
            images.extend([v^x for v in images])
        yield images


def span(xs):
    V = {0}
    for a in xs:
        V |= {x^a for x in V}
    return V


def possible(r,z):
    from itertools import combinations_with_replacement
    group = list(upper(r))
    assert len(group)==1<<(r*(r-1)//2)
    total = count = keep = 0
    multiplicities = Counter()
    for a in combinations_with_replacement(range(1,1<<r),z):
        total += 1
        if len(span(a)) != 1<<r:
            continue
        count += 1
        for x in set(a):
            rest = list(a)
            rest.remove(x)
            if x not in span(rest):
                continue
            if not any(g[x]!=x and sorted(g[i] for i in rest)==rest for g in group):
                break
        else:
            keep += 1
            multiplicities[max(Counter(a).values())] += 1
    assert not keep or z-r<=3
    return [r,z,total,count,keep,sorted(multiplicities.items())]


def planes():
    # Check the local rank-three argument on an abstract pair of ternary
    # nodes. Directions in the two independent planes use bits 0,1 and 2,3.
    X,Y = {0,1,2,3},{0,4,8,12}
    A = {tuple(sorted(span(t))) for t in combinations(range(1,16),3)}
    A = [set(t) for t in A if len(t)==8]
    assert len(A)==15
    sig = Counter()
    for Q in A:
        if X<=Q or Y<=Q:
            continue
        for d in (1,2,3):
            zero = {v for v in range(16) if (v&d).bit_count()%2==0}
            assert X&zero != X
            shared = Q&zero
            assert len(shared)==4 and not shared<=X and not shared<=Y
            # Restoring the deficiency on this pair in a space vanishing
            # at d forces the other single plane.
            assert len(zero)==8 and Y<=zero
            sig[len(shared),len(shared&X),len(shared&Y)] += 1
    return [[*k,m] for k,m in sorted(sig.items())]


def mixed():
    # Exhaust both the bit model and arbitrary actual colors on a ternary join.
    colors = range(4)
    possible_types = [tuple(c) for j in range(1,5) for c in combinations(colors,j)]
    def free(a,b,c):
        return {min((i,j,k),(j,k,i),(k,i,j)) for i,j,k in product(a,b,c) if i!=j or j!=k}
    def maj(a):
        return int(sum(a)>=2)
    ct = Counter()
    for s in product(possible_types,repeat=3):
        concrete = free(*s)
        for bits in product(range(2),repeat=4):
            bs = [(bits[x[0]],) if len(x)==1 else (0,1) for x in s]
            binary = free(*bs)
            if binary:
                assert concrete
                if len(concrete)==1:
                    c, = concrete
                    assert len(binary)==1 and maj(tuple(bits[x] for x in c))==maj(next(iter(binary)))
            ct[min(2,len(concrete)),len(binary)] += 1
    assert sum(ct.values())==54000
    return [[*k,v] for k,v in sorted(ct.items())]


if __name__ == "__main__":
    data = dict(palettes=palettes(),ranks=[possible(r,z) for r in range(1,4)
                for z in range(r+1,8)],planes=planes(),mixed=mixed())
    print("Fixed and variable parities",data["palettes"])
    print("Unsigned mark rank checks",data["ranks"])
    print("Plane checks",data["planes"],"join checks",data["mixed"])
    Path("a5_parity.json").write_text(json.dumps(data,indent=1)+"\n",encoding="utf-8")
