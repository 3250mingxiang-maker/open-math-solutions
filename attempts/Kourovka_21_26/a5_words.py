"""Signed A5 words. Test all subgroups on a four-point 2-block."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product, permutations
import json
from pathlib import Path

# A group element first permutes positions, then flips the indicated signs.
# On values 0,1,2,3,4,5 we have U,C+,C-,B,A+,A-.
omega = range(4)
flip = (0,2,1,3,5,4)
rows = [(p,b) for p in permutations(omega) if p[0]//2==p[1]//2 for b in range(16)]
number = {g:i for i,g in enumerate(rows)}


def multiply(g,h):
    p,b = g
    q,c = h
    return number[tuple(q[i] for i in p), b ^ sum(((c>>j)&1)<<i for i,j in enumerate(p))]


def move(g,v):
    p,b = g
    return tuple(flip[v[j]] if b>>i & 1 else v[j] for i,j in enumerate(p))


def subgroups():
    # Grow subgroups by extensions of index two.
    n = len(rows)
    assert n==128 and rows[0]==(tuple(omega),0)
    table = [[multiply(x,y) for y in rows] for x in rows]
    inv = [r.index(0) for r in table]
    conj = [[table[table[i][j]][inv[i]] for j in range(n)] for i in range(n)]
    found = {1}
    queue = [(1,[0])]
    for mask,group in queue:
        yield mask
        if len(group)==n:
            continue
        for i in range(1,n):
            if mask>>i & 1 or not mask>>table[i][i] & 1:
                continue
            if any(not mask>>conj[i][j]&1 for j in group):
                continue
            extra = [table[i][j] for j in group]
            a = mask+sum(1<<j for j in extra)
            if a in found:
                continue
            assert a.bit_count()==2*len(group)
            found.add(a)
            queue.append((a,group+extra))


def setof(v):
    return sum((x<3)<<i for i,x in enumerate(v))


def experiment():
    W = list(product(range(6),repeat=4))
    reduced = [w for w in W if 0 not in w]
    act = {w:[move(g,w) for g in rows] for w in W}
    fixed = {w:sum((w==a)<<i for i,a in enumerate(act[w])) for w in W}
    mark = {w:setof(w) for w in W}
    # A single check in the largest group implies the U-removal
    # containments for its subgroups, using no conjugation.
    good = Counter()
    for w in W:
        k = sum(mark[v]&~mark[w]==0 and fixed[v]&~fixed[w]==0 for v in reduced)
        assert k>=1
        good[k]+=1
    # The minimum is measured among proper subsets of the given support.
    # For a conjugate containment undo the conjugation before comparing.
    counts = Counter()
    records = Counter()
    changes = {}
    for w in reduced:
        D = mark[w]
        if not D or D.bit_count()>2 or D in (3,12):
            continue
        signs = [0]*(1<<D.bit_count())
        change = {i:0 for i in omega if D>>i&1}
        for j,v in enumerate(act[w]):
            dst = mark[v]
            if dst==D:
                idx = tuple(v[i] for i in omega if D>>i & 1)
                signs[sum((t-1)<<c for c,t in enumerate(idx))] |= 1<<j
            else:
                for i in change:
                    if D&~dst != 1<<i:
                        continue
                    if D.bit_count()==1 or dst&~D==1<<(i^1):
                        change[i] |= 1<<j
        changes[w] = signs+list(change.values())
    for group in subgroups():
        n = group.bit_count()
        counts[n]+=1
        classes = [set() for _ in range(16)]
        for v in reduced:
            classes[mark[v]].add(group & fixed[v])
        smaller = [set().union(*(classes[e] for e in range(d) if not (e&~d)))
                   for d in range(16)]
        for w in reduced:
            D = mark[w]
            f = group & fixed[w]
            if any(not s&~f for s in smaller[D]):
                continue
            sz = D.bit_count()
            records[n,sz]+=1
            if sz:
                assert w in changes and all(group&b for b in changes[w])
    assert sum(counts.values())==sum(n for k,n in counts.items() if k&(k-1)==0)
    data = [[n,m,*[records[n,t] for t in range(3)]] for n,m in sorted(counts.items())]
    assert len(counts)==8 and sum(good.values())==1296
    return {"table":data,"minimum":min(good),"sum":sum(k*v for k,v in good.items())}


if __name__=="__main__":
    result = experiment()
    print("Signed subgroups",sum(r[1] for r in result["table"]),
          "U-free words of minimal support",sum(sum(r[2:]) for r in result["table"]))
    print(result)
    Path("a5_words.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
