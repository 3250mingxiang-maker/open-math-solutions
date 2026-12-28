"""Compare the direct GAP groups with the permutation and projection counts.

No submission imports. In addition to equality we check the inventory,
Sylow constraints, tuple mass identities and the number of simultaneous
target choices, then falsify both individual and common pieces of data.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from copy import deepcopy
from fractions import Fraction
from math import prod
from pathlib import Path
import json


def inventory():
    outer = {"S5":(120,2), "L7d":(336,2), "L8f":(1512,3),
             "L9dfV":(1440,4)}
    for s in "dfm":
        outer["L9"+s] = 720,2
    sides = {}
    for n in "123":
        outer["L9df"+n] = 1440,2
        sides["B"+n] = 10368,2
    for letter,axes,order in [("D","123",20736), ("W","1234567",10368)]:
        for i in axes:
            sides[letter+i] = order,2
            for j in axes.replace(i,""):
                sides[letter+i+j] = order,4
    for s in "01 02 10 11 12 20 21 22".split():
        sides["T"+s] = 5184,3
    pairs = {(x,y) for x in outer for y in sides if outer[x][1] == sides[y][1]}
    assert len(outer)==10 and len(sides)==69 and len(pairs)==160
    return outer,sides,pairs


def integral(tree):
    if type(tree) is list:
        for node in tree:
            integral(node)
    else:
        assert type(tree) is str or (type(tree) is int and tree > 0)


def power(n, p):
    z = 1
    while n % p == 0:
        z *= p
        n //= p
    return z


def local(row, order, size):
    p,P,count,core,distinct,spectrum = row
    assert p in (2,3,5,7) and P==power(order,p)>1 and order%(count*P)==0
    assert count%p == 1 and P%core==0 and 1<=distinct<=count
    assert spectrum and sorted({tuple(r[:3]) for r in spectrum})==[tuple(r[:3]) for r in spectrum]
    for h,e,w,m in spectrum:
        assert P%h==0 and h%core==0 and h%e==0 and size%e==0
        # e is the order of the projection of the actual minimum.
        assert P//h*e >= power(size,p)
        assert w*m*h % P == 0
    num = sum(u[3] for u in spectrum)
    hits = sum(u[2]*u[3] for u in spectrum)
    assert num<=distinct and hits<=count and (core==spectrum[0][0])==(num==1)
    return num, hits


def mass(col, bound):
    assert col and [x for x,w in col]==sorted({x for x,w in col})
    assert 0 < col[0][0] <= col[-1][0] <= bound
    return sum(w for x,w in col), sum(w*x for x,w in col)


def factor_checks(r, pair, easy):
    name,n,q,rows,orb,plain,choices = r
    assert (n,q)==pair and n%q==0
    k = n//q
    assert [t[0] for t in rows] == sorted({t[0] for t in rows})
    assert prod(t[1] for t in rows)==n
    tests = {t[0]:local(t,n,q) for t in rows}
    all_left = prod(t[2] for t in rows)
    assert mass(orb,k)[1]==all_left and all(k%d==0 for d,_ in orb)
    if easy:
        assert orb==[[all_left,1]]
    # Count triples (left tuple, right tuple, successful kernel element)
    # once by pairs and once by left tuples and kernel elements.
    triples = k*all_left*prod(w for _,w in tests.values())
    assert mass(plain,k)==(all_left**2,triples)
    assert mass(choices,k)==(all_left**2*prod(d for d,_ in tests.values()),triples)
    return all_left,choices[0][0],{p:d for p,(d,_) in tests.items()}


def index(d):
    a = d["factors"]
    b = d["matches"]
    assert set(d)=={"factors","matches"}
    integral(a)
    integral(b)
    assert all(len(r)==7 for r in a) and all(len(r)==13 for r in b)
    aa,bb = {r[0]:r for r in a},{tuple(r[:2]):r for r in b}
    assert len(aa)==len(a) and len(bb)==len(b)
    return aa,bb


def compare(primary, gap):
    A,B = index(primary)
    C,D = index(gap)
    outer,sides,pairs = inventory()
    assert set(A)==set(outer)|set(sides) and set(B)==pairs
    assert A==C and B==D
    tables = {g:factor_checks(r,(outer|sides)[g],g in sides) for g,r in A.items()}
    ratios = []
    for key,t in B.items():
        a,b,n,q,p,P,np,core,distinct,spectrum,plain,choices,lower = t
        assert q==A[a][2]==A[b][2] and n*q==A[a][1]*A[b][1]
        assert p==min(x for x in (2,3) if q%x==0)
        e = [next(r for r in A[g][3] if r[0]==p) for g in key]
        assert P*q==e[0][1]*e[1][1] and np==e[0][2]*e[1][2]
        d,_ = local([p,P,np,core,distinct,spectrum],n,q)
        # All other Sylows and their minima split as direct products.
        for g in key:
            d *= prod(x for r,x in tables[g][2].items() if r!=p)
        assert plain==(tables[a][0]*tables[b][0])**2 and choices==plain*d
        assert lower==tables[a][1]*tables[b][1]
        ratios.append(Fraction(q*lower,n))
        assert ratios[-1] <= 1
    assert Counter(t[3] for t in B.values())=={2:104,3:8,4:48}
    return min(ratios)


def read_gap(path):
    data = {"factors":[], "matches":[]}
    for line in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        assert isinstance(row,list) and len(row) in (7,13)
        data["factors" if len(row)==7 else "matches"].append(row)
    return data


def corrupt(primary, audit):
    # Test the coverage and the complete record comparison as well as
    # several arithmetic checks on identical but invalid pairs of files.
    def reject(a,b):
        try:
            compare(a,b)
        except AssertionError:
            return 1
        raise RuntimeError("undetected negative mutation")

    changes = 0
    for key in ["factors","matches"]:
        for other in [False,True]:
            x = deepcopy(audit)
            x[key].pop()
            changes += reject(x if other else primary,x)
        x = deepcopy(primary)
        x[key].append(deepcopy(x[key][-1]))
        changes += reject(x,audit)
    for j in [2,3,4,5,6,7,8,10,11,12]:
        x = deepcopy(primary)
        x["matches"][0][j] += 1
        changes += reject(x,audit)
        if j not in (7,8):
            changes += reject(x,x)
    for path in [(3,0,1),(3,0,2),(3,0,5,0,3),(4,0,0),(5,0,1),(6,0,0)]:
        x = deepcopy(primary)
        r = next(t for t in x["factors"] if t[0]=="L7d")
        for i in path[:-1]:
            r = r[i]
        r[path[-1]] += 1
        changes += reject(x,audit)
        changes += reject(x,x)
    for j in range(4):
        x = deepcopy(audit)
        t = next(r for r in x["matches"] if r[:2]==["L7d","W1"])
        t[9][0][j] += 1
        changes += reject(primary,x)
    x = deepcopy(primary)
    x["matches"][0][2] = str(x["matches"][0][2])
    changes += reject(x,audit)
    x = deepcopy(primary)
    x["matches"][0][12] = False
    changes += reject(x,x)
    return changes


def main():
    data = json.loads(Path("matched.json").read_text(encoding="utf-8"))
    gap = read_gap(Path("audit_matched.txt"))
    ratio = compare(data,gap)
    n = corrupt(data,gap)
    assert n==42
    rows = data["matches"]
    print("All 79 kernel profiles and 160 matched subgroup computations agree.")
    print("Range of group orders",min(r[2] for r in rows),max(r[2] for r in rows))
    print("Different minimum orders",sum(len({z[0] for z in r[9]})>1 for r in rows))
    print("Smallest guaranteed fraction",ratio)
    print("Rejected",n,"mutations.")


if __name__=="__main__":
    main()
