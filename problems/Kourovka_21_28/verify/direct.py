"""Independent small-instance checks using group elements, not torus weights.

Run explore.py first for the comparison values. No external packages.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, prod
from pathlib import Path
import json


def a5():
    V = [a for a in permutations(range(5))
         if sum(a[i] > a[j] for i in range(5) for j in range(i+1,5)) % 2 == 0]
    assert V[0] == tuple(range(5)) and len(V) == 60
    ix = {x:i for i,x in enumerate(V)}
    mul = [[ix[tuple(x[k] for k in y)] for y in V] for x in V]
    inv = [row.index(0) for row in mul]
    U = frozenset(range(60))
    assert all(frozenset(row)==U for row in mul)
    assert all(mul[inv[x]][x]==0 for x in U)
    conj = [[mul[mul[x][y]][inv[x]] for y in range(60)] for x in range(60)]
    # Closure under right multiplication by each previously chosen generator.
    def close(gens):
        seen, queue = {0}, [0]
        for x in queue:
            for y in gens:
                z = mul[x][y]
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
        return frozenset(seen)
    seen, queue = {frozenset([0])}, [(frozenset([0]),())]
    for H, gens in queue:
        for x in U-H:
            K = close(gens+(x,))
            if K not in seen:
                seen.add(K)
                queue.append((K,gens+(x,)))
    assert len(seen)==59 and U in seen
    counts = Counter()
    for H in seen-{U}:
        C = [set(c[x] for x in H) for c in conj]
        assert set.intersection(*C) == {0}  # every proper subgroup core-free
        missed = U-set.union(*C)
        counts[F(len(missed),60)] += 1
    assert min(counts) == F(1,3)
    print("A5 proper subgroups",sum(counts.values()),"minimum",min(counts),
          "at",counts[min(counts)],"subgroups")


def matrices(q,n,expected):
    # For q=4 the bits encode 1 and X in F_2[X]/(X^2+X+1).
    add = (lambda x,y:x^y) if q==4 else (lambda x,y:(x+y)%q)
    mul4 = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
    mul = (lambda x,y:mul4[x][y]) if q==4 else (lambda x,y:x*y%q)
    assert q in (2,3,4)
    vec = list(product(range(q),repeat=n))
    ix = {x:i for i,x in enumerate(vec)}
    lines = []
    for v in vec[1:]:
        if next(x for x in v if x)!=1:
            continue
        span = frozenset(ix[tuple(mul(t,x) for x in v)] for t in range(1,q))
        lines.append((ix[v],span))
    assert len(lines)*(q-1)==q**n-1
    planes = {}
    if n==4:
        assert q==2
        for i in range(1,16):
            for j in range(i+1,16):
                planes[frozenset((i,j,i^j))]=(i,j)
        assert len(planes)==35
    def dot(a,b):
        z=0
        for x,y in zip(a,b):
            z=add(z,mul(x,y))
        return z
    images = {x:[dot(x,v) for v in vec] for x in vec}
    terms = [(p, q-1 if q==3 and sum(p[i]>p[j] for i in range(n)
              for j in range(i+1,n))%2 else 1) for p in permutations(range(n))]
    count, misses = Counter(),Counter()
    for rows in product(vec[1:],repeat=n):
        det=0
        for p,sign in terms:
            z=sign
            for i,j in enumerate(p):
                z=mul(z,rows[i][j])
            det=add(det,z)
        if not det:
            continue
        count[det]+=1
        image = [ix[y] for y in zip(*(images[x] for x in rows))]
        assert len(set(image))==len(vec)
        if all(image[i] not in span for i,span in lines):
            misses[det,1]+=1
        if planes and all(image[i] not in span or image[j] not in span
                          for span,(i,j) in planes.items()):
            misses[det,2]+=1
    gen = 1 if q==2 else 2
    det=1
    for a in range(q-1):
        assert count[det]==prod(q**n-q**j for j in range(n))//(q-1)
        for k in range(1,n//2+1):
            value=F(misses[det,k],count[det])
            if (q,n)==(3,2):
                assert value==(F(1,4) if a==0 else F(1,2))
            else:
                assert value==expected[q,n,k,gcd(gcd(n,q-1),a)]
            print("GL",n,q,"det",det,"k",k,misses[det,k],"/",count[det],"=",value)
        det=mul(det,gen)
    assert det==1


if __name__=="__main__":
    a5()
    rows=json.loads(Path("explore.json").read_text(encoding="utf8"))["linear"]
    expected={(r["q"],r["n"],r["k"],r["exponent_gcd"]):F(r["delta"]) for r in rows}
    for q,n in [(2,2),(2,3),(2,4),(3,2),(3,3),(4,2),(4,3)]:
        matrices(q,n,expected)
