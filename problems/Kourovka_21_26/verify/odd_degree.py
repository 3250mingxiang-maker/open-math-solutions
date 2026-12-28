"""Exact checks for the odd-degree lifting arguments in §§52–58."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import json



def involutions():
    # Swap the last two letters of each triple independently. Allow
    # exchange of the last two triples. Enumerate compatible flips
    # by solving the cocycle identities modulo translation of the words.
    actions = []
    for x,y,z,u in product(range(2),repeat=4):
        signs = (x,y,z)
        actions.append(tuple(3*(3-i if i and u else i)+((-j if signs[i] else j)%3)
                             for i,j in product(range(3),repeat=2)))
    assert len(set(actions))==16 and actions[0]==tuple(range(9))
    size = len(actions)
    perm = {a:i for i,a in enumerate(actions)}
    def var(g,j):
        return 1<<(9*g+j)
    rows = {}
    def impose(e):
        while e:
            pivot = e&-e
            if pivot not in rows:
                rows[pivot]=e
                return
            e ^= rows[pivot]
    for g,a in enumerate(actions):
        for h,b in enumerate(actions):
            f=perm[tuple(a[i] for i in b)]
            for i,j in enumerate(a):
                impose(var(f,j)^var(g,j)^var(h,i))
    rank=len(rows)
    # In each position orbit translate the coordinates so that
    # fixed transports from a representative have zero offset there.
    for i in range(9):
        rep = min(a[i] for a in actions)
        g = next(g for g,a in enumerate(actions) if a[rep]==i)
        impose(var(g,i))
    space=[0]
    for j in reversed(range(size*9)):
        bit=1<<j
        if bit in rows:
            space=[w^bit if (w&rows[bit]).bit_count()%2 else w for w in space]
        else:
            space += [w^bit for w in space]
    assert rank==129 and len(rows)==134 and len(space)==1024
    fixed = []
    for a in actions:
        tab=Counter()
        table={}
        for b in range(512):
            y=b^sum((1<<j) for i,j in enumerate(a) if b&(1<<i))
            table[y]=table.get(y,0)|(1<<b)
            tab[y]+=1
        assert all(tab[y]==bits.bit_count() for y,bits in table.items())
        fixed.append(table)
    free=Counter()
    for w in space:
        bad=0
        for g in range(1,size):
            bad |= fixed[g].get((w>>(9*g))&511,0)
        good = 512-bad.bit_count()
        assert good%size==0 and good>=32
        if w==0:
            assert good==32
        free[good//size]+=1
    return dict(rank=rank,gauged_rank=len(rows),counts=sorted(free.items()))


def counts():
    # Boundary conditions of §§52 and 53. Rational form for (64).
    test64=F(1,8)+F(7,64)+F(7,128)**6
    assert test64<F(1,4)
    for q,l in ((7,9),(3,49)):
        assert q**l-q>(2**(l+3)+4)*(q+1)
    assert 2*3+3 < 3*7 and 7**3 < 3**7
    assert 5**48*5184<3**56*2**21*7**8
    # (67), the two uniform majorants, and integer base comparisons.
    c=F(2*3+4*8,3*7**6)+F(28,2*7**6)+F(4*8,7**3)+F(3*27,7**3)+F(2*28,7**5)
    big=5*F(3,49)**5+4*F(3,7)**5+3*F(3,4)**5+4*F(3,18)**5
    many=5*F(2,9)**15+4*F(2,3)**15+3*F(6,7)**15
    assert 7**3>max(4**4,18**2) and 31*3**4>7**4 and 31>3**3
    assert max(c,big,many)<1
    assert 15**3<=2**15 and 15*3**5<=2**15
    assert 16**3<2*15**3 and 16**3*3<8*15**3
    assert 2*(7**2+7+1)+32*2+3<7**3
    # (69), six times its margin, without real powers.
    small=[]
    for v in range(5,41,2):
        p=next(x for x in range(3,v+1,2) if v%x==0)
        j=1
        while p**j<v:
            j+=1
        if p**j!=v:
            continue
        order=p**(j*j)*prod(p**(2*i)-1 for i in range(1,j+1))
        U=order&-order
        I=1 if j==1 else 11 if v==9 else U
        assert 2*U<=2**(2*v-1)
        left=3*27**((v-1)//2)
        six=6*left-13-6*I*(7**(2*v//3)+7**(v//2))-24*U
        assert six>0
        small.append([v,U,I,six])
    assert 27**120>41**18*7**164 and 27**3*41**18>42**18*7**4
    # Multiplicity tests of §§55 and 58 and the primitive permutation bound.
    assert 7**9-7>(2**18+4)*8
    assert 3**49-3>(2**74+4)*4
    assert (2*7)**2<=2**24
    return dict(test64=str(test64),test67=[str(x) for x in (c,big,many)],
                test69=small,bound=5**48*5184)


def plane_lists():
    # F_49 as F_7[i]. Test all three coset types of §58.2.
    def mul(a,b):
        x,y=a
        u,v=b
        return ((x*u-y*v)%7,(x*v+y*u)%7)
    nonzero=set(product(range(7),repeat=2))-{(0,0)}
    def pow16(v):
        for _ in range(4):
            v=mul(v,v)
        return v
    mu=[v for v in nonzero if pow16(v)==(1,0)]
    assert len(mu)==16
    plane=[{v:mul(a,(v[0],s*v[1])) for v in nonzero}
           for a in mu for s in (1,-1)]
    images=sorted({pow16(v) for v in nonzero})
    assert len(images)==3 and len({tuple(sorted(g.items())) for g in plane})==32
    def line(v):
        a,b=v
        return 7 if a==0 else b*pow(a,-1,7)%7
    checks=Counter()
    for i,j in combinations(range(3),2):
        A=[v for v in nonzero if pow16(v)==images[i] and line(v) in (0,1)]
        B=[v for v in nonzero if pow16(v)==images[j] and line(v) in (2,3)]
        assert len(A)==len(B)==4
        for x,y in product(A,B):
            assert (x[0]*y[1]-x[1]*y[0])%7
            orbit={frozenset([g[x],g[y]]) for g in plane}
            assert len(orbit)==32
            assert all({pow16(v) for v in s}=={images[i],images[j]} for s in orbit)
            checks[i,j]+=1
    # All zero-set lists with one or two marks on a seven-point block.
    low=range(1,7)
    upper=product([0,1,6],[2,3,4,5])
    b=[{x} for x in low]+[set(x) for x in upper]
    assert len(b)==18 and all(s!={(-x)%7 for x in s} for s in b)
    return dict(single=len(b),two=sum(checks.values()),order=len(plane))


def main():
    data=dict(flips=involutions(),bounds=counts(),lists=plane_lists())
    print("Odd degrees",data)
    Path("odd_degree.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
