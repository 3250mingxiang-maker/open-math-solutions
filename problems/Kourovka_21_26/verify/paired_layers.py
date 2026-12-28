"""Exact finite checks of the sign, dual and line calculations of §§48–49."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json


def rank(a,p):
    a=[list(r) for r in a]
    n=0
    for j in range(len(a[0])):
        b=next((i for i in range(n,len(a)) if a[i][j]%p),None)
        if b is None:
            continue
        a[b],a[n]=a[n],a[b]
        a[n]=[(x*pow(a[n][j],-1,p))%p for x in a[n]]
        for i in range(n+1,len(a)):
            if a[i][j]%p:
                a[i]=[(x-a[i][j]*y)%p for x,y in zip(a[i],a[n],strict=True)]
        n+=1
    return n


def rank_49():
    # On each of seven binary summands use multiplication by x in
    # F_2[x]/(x^3+x+1). All traces here are binary dot products with
    # the seven nonzero dual vectors, in any fixed order.
    h=7
    def advance(x):
        return 2*x ^ (11 if x>=4 else 0)
    assert {advance(x) for x in range(8)}==set(range(8))
    cyc=[1]
    for _ in range(6):
        cyc.append(advance(cyc[-1]))
    assert set(cyc)==set(range(1,8)) and advance(cyc[-1])==1
    s=[tuple((-1)**((x&b).bit_count()) for b in range(1,8)) for x in range(8)]
    dual=tuple(next(c for c in range(7)
                    if all(s[x][c]==s[advance(x)][j] for x in range(8)))
               for j in range(7))
    assert sorted(dual)==list(range(7)) and all(c!=i for i,c in enumerate(dual))
    assert all(s[a^b]==tuple(x*y for x,y in zip(s[a],s[b],strict=True))
               for a,b in product(range(8),repeat=2))
    # This never constructs the ambient high dimensional affine group.
    # Seven independent characters per summand, 49 over F_7. Rows with
    # one active summand suffice to witness the span of the orbit.
    assert {v[0] for v in s if len(set(v))==1}=={1}
    assert len(set(s))==8
    words={tuple(1 if i!=l else s[a][j] for i in range(h) for j in range(h))
           for l in range(h) for a in range(8)}
    assert len(words)==50 and rank(sorted(words),7)==49
    assert rank([[(1-t)//2 for t in w] for w in sorted(words)],2)==21
    f=[next(i for i in range(1,7) if pow(r,i,7)==1) for r in (3,5,29)]
    assert f==[6,6,1]
    # Check all element fixed counts of the order-7 operator on the
    # binary three-space. Transposition preserves the nullity of g-1,
    # as does replacing g by its inverse.
    fixed=[]
    for i in range(7):
        a=[tuple(1 if j==l else 0 for l in range(3)) for j in range(3)]
        image=list(range(8))
        for _ in range(i):
            image=list(map(advance,image))
        m=[[((image[1<<j]>>l)&1)^a[j][l] for l in range(3)] for j in range(3)]
        dim=3-rank(m,2)
        assert dim==3-rank(list(zip(*m,strict=True)),2)
        fixed.append(2**dim)
    assert fixed==[8]+[1]*6 and {1,2,4}.isdisjoint({3,5,6})
    return dict(rank=49,orbit=8**7,degree=[8**7*t for t in f],
                order=8**7*7**57,first_block=dual,fixed=fixed)


def fields():
    result=[]
    for r,q,ell in [(5,25,3),(3,81,5)]:
        n=q-1
        h=n//(2*ell)
        assert pow(r,1 if q==25 else 2,h)==1
        f=2 if q==25 else 4
        assert next(i for i in range(1,f+1) if pow(r,i,ell)==1)==f
        # Exponents in a cyclic multiplicative group. A collision at the
        # single excluded zero or among shifted ell-cosets is tested by
        # explicit field sums. Find a monic primitive polynomial by
        # enumerating the companion recurrences.
        def digits(v):
            return [(v//r**i)%r for i in range(f)]
        def value(v):
            return sum((a%r)*r**i for i,a in enumerate(v))
        def add(x,y):
            return value([a+b for a,b in zip(digits(x),digits(y),strict=True)])
        for m in range(1,q):
            # x^f encoded by m, multiply all nonzero powers by x.
            powers=[1]
            while True:
                x=digits(powers[-1])
                z=value([a+b*x[-1] for a,b in zip([0]+x[:-1],digits(m),strict=True)])
                if z in powers or z==0:
                    break
                powers.append(z)
            if z==1 and len(powers)==n:
                break
        assert sorted(powers)==list(range(1,q))
        log={v:j for j,v in enumerate(powers)}
        cols=Counter()
        for label in range(h):
            allowed=[v for i,v in enumerate(powers) if i%h==label and i%ell]
            assert len(allowed)==2*(ell-1)
            for t in range(q):
                nonzero={add(x,t) for x in allowed}-{0}
                nc=len({log[x]%(n//ell) for x in nonzero})
                assert nc>=2
                cols[nc]+=1
        result.append([q,sorted(cols.items())])
    return result


def subspaces(n):
    # Enumerate by unique row-reduced generator matrix, retaining only
    # subspaces whose projection on every coordinate is nonzero.
    for a in range(1,n+1):
        for piv in combinations(range(n),a):
            free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
            for x in product(range(3),repeat=len(free)):
                rows=[[int(j==p) for j in range(n)] for p in piv]
                for (i,j),t in zip(free,x,strict=True):
                    rows[i][j]=t
                if any(not any(c) for c in zip(*rows,strict=True)):
                    continue
                yield {tuple(sum(u*v for u,v in zip(b,c,strict=True))%3
                             for c in zip(*rows,strict=True)) for b in product(range(3),repeat=a)}


def all_lifts():
    # Independent flips of the four triples, binary sibling and top swaps.
    # Each triple's minority position has three choices. Exhaust all
    # completely supported T and take the full ambient 2-normalizer of T.
    n=4
    space=set(product(range(3),repeat=n))
    perms=[tuple((i//2^z)*2+(i%2^a[i//2]) for i in range(n))
           for a in product(range(2),repeat=2) for z in range(2)]
    actions=[{v:tuple(v[j]*s%3 for j,s in zip(g,signs,strict=True)) for v in space}
             for g in perms for signs in product([1,2],repeat=n)]
    assert len({tuple(a[x] for x in sorted(space)) for a in actions})==128
    assert all(actions[0][x]==x for x in space)
    dist=Counter()
    free=Counter()
    for T in subspaces(n):
        H=[a for a in actions if all(a[x] in T for x in T)]
        ker=sum(all(a[x]==x for x in T) for a in H)
        p=min(len([a for a in H if a[z]==z and a[w]==w]) for z in T for w in T)
        assert p==ker
        good=0
        for z in T:
            K=[a for a in H if a[z]==z]
            good+=sum(all(a[x]!=x for a in K[1:]) for x in space)
        assert good>0
        dist[len(T),len(H),ker]+=1
        free[good]+=1
    return dict(groups=[[list(k),v] for k,v in sorted(dist.items())],
                free=sorted(free.items()),supported=sum(dist.values()))


def numbers():
    def error(p,c):
        return F((2*p)**c,2**((p-1)*p**(c-1)//2))+F(6*(2*p)**c,2**(p**c))
    bounds=[error(3,3),error(5,2)]
    assert max(bounds)<1 and 2**7-2**4>=12
    # Rebuild Aff(9)'s linear 2-Sylow using explicit permutations.
    def times(i,j):
        a,b=i%3,i//3
        c,d=j%3,j//3
        return (a*c-b*d)%3+3*((a*d+b*c)%3)
    perms=[tuple(times(i,x) for x in range(9)) for i in range(1,9)]
    perms.extend([tuple(g[x%3+3*((-(x//3))%3)]
                        for x in range(9)) for g in perms.copy()])
    assert len(set(perms))==16
    assert all(tuple(a[i] for i in b) in perms for a in perms for b in perms)
    v=sum(sum(tuple(word[i] for i in a)==word for a in perms)==1
          for word in product(range(2),repeat=9))
    assert v>=224
    return dict(boundary=[str(a) for a in bounds],free_nine=v)


def main():
    d=dict(equality=rank_49(),fields=fields(),triples=all_lifts(),affine=numbers())
    Path("paired_layers.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    print("Signed basis equality example:",d["equality"])
    print("Rational line colors:",d["fields"],"affine:",d["affine"])
    print("Four triples:",d["triples"]["supported"],"spaces, counts",d["triples"]["free"])


if __name__=="__main__":
    main()
