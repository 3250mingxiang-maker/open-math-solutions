"""Finite tests of the common-line list argument in solution.md §34.

The combinatorial scan includes all degree-eight matchings of unlike
siblings, all partial bijections of size two as edge prohibitions, and
one arbitrary single-color prohibition at a free endpoint of every path.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import json


def line(q,p):
    # Only the three small prime fields are needed.
    def coset(x,m):
        return min(x*a%q for a in range(1,q) if pow(a,m,q)==1)
    two=1
    while (q-1)%(two*2)==0:
        two*=2
    assert two*p==q-1
    a=sorted({coset(i,two) for i in range(1,q)})
    b=sorted({coset(i,p) for i in range(1,q)})
    assert len(a)==p and len(b)==two
    records=[]
    for shift in range(q):
        edges={(coset(v,two),coset((v+shift)%q,p))
               for v in range(1,q) if (v+shift)%q}
        row=sorted(sum((x,y) in edges for y in b) for x in a)
        col=sorted(sum((x,y) in edges for x in a) for y in b)
        if q==7:
            assert row==([1,1,2] if shift else [2,2,2])
            assert col==([2,2] if shift else [3,3])
        elif q==11:
            assert min(col)>=3
        else:
            assert q==13 and min(row)>=2
        records.append((tuple(row),tuple(col)))
    return [[list(u),list(v),n] for (u,v),n in sorted(Counter(records).items())]


def trees(n):
    if n==1:
        return [(0,)]
    h=n//2
    out=[]
    for u,v in product(trees(h),repeat=2):
        z=tuple(h+i for i in v)
        out.extend([u+z,z+u])
    return out


def partial(a):
    if not a:
        yield ()
        return
    i=a[0]
    yield from partial(a[1:])
    for j in a[1:]:
        if i//2!=j//2:
            for m in partial(tuple(t for t in a[1:] if t!=j)):
                yield ((i,j),*m)


def canonical(m,t):
    return tuple(sorted(tuple(sorted((t[i],t[j]))) for i,j in m))


def paths(n,m):
    # On leaves, join each bottom binary pair and the matching.
    deg=set(i for e in m for i in e)
    nxt={i:j for a,b in m for i,j in ((a,b),(b,a))}
    left=set(range(n))-deg
    out=[]
    while left:
        i=min(left)
        j=i^1
        while j in nxt:
            j=nxt[j]^1
        assert i!=j and j in left
        out.append((i,j))
        left.remove(i)
        left.remove(j)
    return out


def graph(n):
    T=trees(n)
    assert len(T)==2**(n-1)
    A=tuple(product(range(3),repeat=n))
    free=[a for a in A if all(any(a[i]!=a[j] for i,j in enumerate(t)) for t in T[1:])]
    assert T[0]==tuple(range(n)) and len(free)==3*len(T)
    full=(1<<len(free))-1
    bit=[[sum(1<<j for j,row in enumerate(free) if row[i]==c) for c in range(3)]
         for i in range(n)]
    total=0
    table=[]
    rel=[((a,c),(b,d)) for a,b in combinations(range(3),2) for c,d in permutations(range(3),2)]
    assert len(rel)==18
    matches=set(partial(tuple(range(n))))
    while matches:
        m=min(matches)
        orbit={canonical(m,t) for t in T}
        assert orbit<=matches
        matches-=orbit
        endpoints=paths(n,m)
        sets=[]
        for i,j in m:
            sets.append([full^((bit[i][a]&bit[j][c])|(bit[i][b]&bit[j][d]))
                         for (a,c),(b,d) in rel])
        for pair in endpoints:
            sets.append([full^x for i in pair for x in bit[i]])
        count=prod(map(len,sets))*len(orbit)
        total+=count
        # Keep every distinct set of compatible words. Repetition does
        # not affect the minimum cardinality.
        states={full}
        for ok in sorted(sets,key=len):
            states={s&r for s in states for r in ok}
            assert 0 not in states
        table.append([m,len(orbit),count,len(states),min(s.bit_count() for s in states)])
    return dict(leaves=n,free=len(free),matchings=sum(row[1] for row in table),
                classes=len(table),instances=total,rows=table,
                minimum=min(row[-1] for row in table))


def main():
    data={"incidence":{str(q):line(q,p) for q,p in [(7,3),(11,5),(13,3)]},
          "graphs":[graph(n) for n in (2,4,8)]}
    print("Small fields",data["incidence"])
    for g in data["graphs"]:
        print("matching checks",[(k,v) for k,v in g.items() if k!="rows"])
    Path("line_lists.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
