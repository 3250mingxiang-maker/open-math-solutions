"""A failed fixed fiber, and full prescribed synchronization above that fiber.

The 2-cell labels in order are U C B A, from largest to smallest
intersection order. All calculations here use literal permutations.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json


def mul(x,y):
    return tuple(x[j] for j in y)


def inverse(x):
    return tuple(x.index(j) for j in range(len(x)))


def even(x):
    return sum(a>b for i,a in enumerate(x) for b in x[i+1:])%2==0


def cycle(*args):
    g=list(range(5))
    for i,j in zip(args,args[1:]+args[:1]):
        g[i-1]=j-1
    return tuple(g)


def group(*generators):
    seen=[identity]
    for y in seen:
        for x in generators:
            z=mul(y,x)
            if z not in seen:
                seen.append(z)
    return frozenset(seen)


def conj(x,S):
    y=inverse(x)
    return frozenset(mul(mul(x,z),y) for z in S)


def onecell(g):
    return frozenset(mul(mul(a,g),b) for a,b in product(P,repeat=2))


def lost(S):
    rows=sorted({conj(x,S) for x in A},key=sorted)
    return [frozenset(x for x in G if conj(x,Y)==X) for X,Y in product(rows,repeat=2)]


def partition(S):
    rows=sorted({conj(x,S) for x in A},key=sorted)
    for a,b in product(rows,repeat=2):
        d={frozenset(mul(mul(h,g),k) for h,k in product(a,b)) for g in P}
        full=[P&c for c in d if len(c)==len(S)**2]
        assert sum(map(len,full))==sum(conj(g,b)!=a for g in P)
        yield full


def fixedword():
    # The projected Sylow has precisely the permutations respecting
    # the nested partitions, including all independent subtree swaps.
    T=[s for s in permutations(range(8))
       if all(all((s[i]//k)==(s[i-i%k]//k) for i in range(8)) for k in (2,4))]
    assert len(T)==128
    wanted=(0,3,2,3,1,3,2,3)
    sizes=(8,4,2,1)
    free=[]
    for w in product(*(range(i,4) for i in wanted)):
        stabilizer=[s for s in T if all(w[i]==w[s[i]] for i in range(8))]
        if len(stabilizer)==1:
            free.append(w)
    assert free==[wanted]
    assert all(any(wanted[s[j]]==0 for j in range(8)) for s in T)
    order=1
    for i in wanted:
        order *= sizes[i]
    assert order==128
    return dict(word="".join("UCBA"[i] for i in wanted),
                necessary_words=len(free),intersection_order=order,
                permutation_order=len(T),orders=[120**8*len(T),60**8,256*len(T)])


identity=cycle()
G=tuple(permutations(range(5)))
A=frozenset(g for g in G if even(g))
x=mul(cycle(1,2),cycle(3,4))
y=mul(cycle(1,3),cycle(2,4))
P=group(x,y,cycle(1,2))
U=P&A
V=group(cycle(1,2,5))
W=group(cycle(5,1,3,4,2))
assert (len(P),len(U),len(V),len(W))==(8,4,3,5) and len(A)==60


def main():
    d={}
    for g in G:
        h=len(P & conj(g,P))
        cell=onecell(g)
        assert h*len(cell)==64
        assert h not in d or d[h]==cell
        d[h]=cell
    cells=[d[h] for h in (8,4,2,1)]
    assert sum(map(len,cells))==120
    assert cells[0]==P
    assert all(P & conj(g,P)==U for g in cells[1])
    assert all(len(A&c)*2==len(c) for c in cells)
    bad3=next(b for b in lost(V) if b==frozenset(g for g in G if conj(g,V)==V))
    bad5=next(b for b in lost(W) if b==frozenset(g for g in G if conj(g,conj(y,W))==W))
    assert bad3&U=={identity,x}
    assert bad5&U=={y,mul(x,y)}
    assert not U-bad3-bad5
    assert U-bad3 and U-bad5
    # No parity constraint. Test all pairs of left/right Sylow pairs.
    all3=lost(V)
    all5=lost(W)
    assert (len(all3),len(all5))==(100,36)
    hist=[Counter(len(cell-b-c) for b,c in product(all3,all5)) for cell in cells]
    assert all(min(h)>0 and sum(h.values())==3600 for h in hist)
    one=Counter()
    for a,b in product(partition(V),partition(W)):
        good=frozenset().union(*a)&frozenset().union(*b)
        record=(len(good),sum(bool(c&good) for c in a),sum(bool(c&good) for c in b))
        assert min(record)>=2
        one[record]+=1
    assert sum(one.values())==3600 and one[2,2,2]==16
    reps=[min(c&A) for c in cells]
    data=fixedword()
    data.update(representatives=[[i+1 for i in g] for g in reps],
                cells=[len(c) for c in cells],
                restricted=[len(U-bad3-bad5),len(P-bad3-bad5)],
                one_side=sorted(one.items()),
                unrestricted_histograms=[sorted(h.items()) for h in hist])
    print("Fixed A5 fiber:",data["word"],"orders",data["orders"],"2-target",data["intersection_order"])
    print("fixed parity vs unrestricted",data["restricted"],
          "least choices per 2-cell for all odd pairs",[min(h) for h in hist])
    Path("a5_fiber.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
