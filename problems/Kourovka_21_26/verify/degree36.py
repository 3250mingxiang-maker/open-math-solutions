"""Dimension 36. Work with exact permutations, incidence and integer counts."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def action():
    # W in degree nine with independent rotations of each ternary block.
    # The six-dimensional binary space is the direct sum of the even
    # subspaces on the blocks. The two-dimensional space is constant
    # inside each block with even sum across the blocks.
    W = {}
    for a,b,c,t in product(range(3),repeat=4):
        s = (a,b,c)
        g = tuple(3*((i+t)%3)+(j+s[i])%3 for i,j in product(range(3),repeat=2))
        W[g] = ((a+b+c)%3,t)
    one = tuple(range(9))
    assert len(W)==81 and all(tuple(g[x] for x in h) in W for g in W for h in W)
    def permute(g,v):
        return sum(((v>>i)&1)<<j for i,j in enumerate(g))
    even = [x for x in range(8) if x.bit_count()%2==0]
    A = [a|(b<<3)|(c<<6) for a,b,c in product(even,repeat=3)]
    B = [sum((7<<3*i) for i in range(3) if (x>>i)&1) for x in even]
    assert len(A)==64 and len(B)==4
    assert len({a^b^c for a in A for b in B for c in [0,511]})==512
    assert all(permute(g,v) in T for T in (A,B) for g in W for v in T)
    # All invariant subspaces by closure under adjoining an orbit.
    subs = {frozenset([0])}
    todo = list(subs)
    orbits = {frozenset(permute(g,x) for g in W) for x in range(512)}
    while todo:
        code = todo.pop()
        for orb in orbits:
            if orb<=code:
                continue
            C = set(code)
            for v in orb:
                if v not in C:
                    C |= {v^u for u in C}
            M = frozenset(C)
            if M not in subs:
                subs.add(M)
                todo.append(M)
    assert len(subs)==8
    # For each larger group appearing in the proof, test all stabilizers
    # in each invariant space, accounting for the kernel of that action.
    groups = [[g for g,(a,t) in W.items() if (a*u+t*v)%3==0]
              for u,v in [(0,1),(1,0),(1,1),(1,-1)]]
    assert all(len(G)==27 for G in groups) and len({tuple(G) for G in groups})==4
    assert all(tuple(g[x] for x in h) in G for G in groups for g in G for h in G)
    counts = []
    for C in sorted(subs,key=len):
        tests = []
        for G in groups+[list(W)]:
            fixed = {x:{g for g in G if permute(g,x)==x} for x in C}
            ker = set.intersection(*fixed.values())
            n = sum(S==ker for S in fixed.values())
            assert n>0 or G==list(W)
            tests.append([len(ker),n])
        counts.append([len(C),tests])
    # The stabilizers in the six-space are the projected Sylow intersections.
    st = set(frozenset(g for g in W if permute(g,x)==x) for x in A)
    minimal = [H for H in st if not any(K<H for K in st)]
    assert len(st)==16 and len(minimal)==12 and all(len(H)==3 for H in minimal)
    mov = Counter(sum(i!=j for i,j in enumerate(next(iter(H-{one})))) for H in minimal)
    assert mov=={3:3,9:9}
    # The minimal images generate W and their commutators generate the sign code.
    M = set().union(*minimal)
    while True:
        N = M | {tuple(g[i] for i in h) for g in M for h in M}
        if N==M:
            break
        M=N
    assert M==set(W)
    assert {x^permute(g,x) for x in A for g in M} == set(A)
    # A 2-Sylow of the permutation normalizer, with common reversal.
    J = [tuple(3*(t*i%3)+(u*j%3) for i,j in product(range(3),repeat=2))
         for t,u in product([1,-1],repeat=2)]
    assert all(tuple(h[g[h[i]]] for i in one) in W for h in J for g in W)
    free = [x for x in range(512) if sum(permute(g,x)==x for g in J)==1]
    assert len(free)>=318 and len(free)%8==0
    return dict(subspaces=counts,minima=sorted(mov.items()),words=len(free),
                classes=len(free)//8)


def incidence():
    # All 7^3 translations, complementary plane-line pairs and both
    # regular orbits of a Sylow 3-subgroup of GL(3,7).
    space = list(product(range(7),repeat=3))
    directions = [x for x in space if next((a for a in x if a),0)==1]
    assert len(directions)==57
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y,strict=True))%7
    pairs = [(i,j) for i,u in enumerate(directions)
             for j,v in enumerate(directions) if dot(u,v)]
    assert len(pairs)==57*49
    colors = [set(x for x in product(range(1,7),repeat=3)
                  if sum(a in (1,2,4) for a in x)==k) for k in (1,2)]
    assert [len(c) for c in colors]==[81,81]
    hist = Counter()
    for O in colors:
        planes = [Counter(dot(x,u) for x in O) for u in directions]
        for t in space:
            cp = [C[dot(t,u)] for C,u in zip(planes,directions,strict=True)]
            cl = [sum(tuple((x+a*y)%7 for x,y in zip(t,v,strict=True)) in O
                      for a in range(1,7)) for v in directions]
            # Remove t only once. It belongs to the plane.
            hist.update(81-cp[i]-cl[j] for i,j in pairs)
    assert sum(hist.values())==2*343*57*49 and min(hist)>32
    return dict(counts=sorted(hist.items()),minimum=min(hist),number=sum(hist.values()))


def arithmetic():
    def margin(q):
        n=q-1
        return Fraction(3*n*n,8)-n-1-Fraction(1,6)-Fraction(16,3)
    assert margin(7)>0 and 3*6>4
    # Lower endpoints for (61). The upper bounds are for |J|/m.
    costs=[]
    for b,c in [(9,1024),(12,1024),(18,65536)]:
        for h in range(2,5):
            for f in [1,2]:
                if 36%(b*h*f):
                    continue
                Q=5**f
                loss=Fraction(1+c*f,Q**(b-h))
                assert loss<1
                costs.append([b,f,h,str(loss)])
    assert 5**9-1025*5**2>2048*5**4
    pair = Fraction(1+4*65536,5**18)+Fraction(12,25**3)
    assert pair<1
    group = (3**9)*5184*32
    assert 5**45*5184 < 3**49*2**21*7**8
    return dict(costs=costs,margin=str(margin(7)),pair=str(pair),
                group=group,affine=group*5**36,bound=5**45*5184)


def edges():
    # Binary positions on two qubits here mean pairs of tensor indices.
    # Use real signs (mod 5) and swaps as representatives of the four
    # projective quaternion elements on each tensor factor.
    counts=Counter()
    for v in product(range(5),repeat=4):
        if next((u for u in v if u),0)!=1:
            continue
        stab=0
        for a,b in product(range(4),repeat=2):
            w=tuple(((-1)**((b&i).bit_count())*v[a^i])%5 for i in range(4))
            stab+=int(any(all(l*x%5==y for x,y in zip(v,w,strict=True))
                          for l in range(1,5)))
        counts[stab]+=1
    assert counts=={1:96,4:60}
    # The normalizer's two reflections on the three groups of three
    # positions, with an additional common reversal of all exponents.
    free=0
    for v in product((-1,1),repeat=9):
        h=sum(all(v[3*i+j]==s*v[3*(i*d%3)+(j*t%3)]
                  for i in range(3) for j in range(3))
              for s,d,t in product((-1,1),repeat=3))
        free+=int(h==1)
    assert free==384
    assert 96*4>1+3*25+5 and 7**4>1+30*(7**2-1)+1+3*7**2+7
    return dict(lines=sorted(counts.items()),free=free,order=8*2**24*3**13)


def main():
    d=dict(action=action(),incidence=incidence(),arithmetic=arithmetic(),edges=edges())
    for tag,D in d.items():
        print(tag,D)
    Path("degree36.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
