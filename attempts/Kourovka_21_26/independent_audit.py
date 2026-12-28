"""Independent arithmetic, catalog coverage and adversarial checks for §§18–76.

No solution module is imported. The group-theoretic estimates have separate
GAP replays. The only Python dependency here is SymPy for primality/factoring.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter, defaultdict
from copy import deepcopy
from csv import DictReader
from fractions import Fraction as Rat
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
import json

from sympy import factorint, primerange

LIMIT = 675_000_000


@lru_cache(None)
def fac(x):
    powers = {int(p): int(a) for p, a in factorint(x).items()}
    assert prod(p**a for p, a in powers.items()) == x
    return powers


def power_list(n):
    for r in primerange(2, n):
        f, q = 1, int(r)
        while q < n:
            yield int(r), f, q
            q, f = q*int(r), f+1


def read_json(name):
    def reject(x):
        raise AssertionError(("noninteger", x))
    return json.loads(Path(name).read_text(encoding="utf-8"),
                      parse_float=reject, parse_constant=reject)


def line_groups(data):
    # Rebuild the table from the prime powers, counting pairs of
    # involutions by multiplying through by the relevant centralizer.
    exact = {16: 3072, 25: 5632, 49: 39936}
    all_fields = []
    for r, e, q in sorted(power_list(4096), key=lambda t: t[2]):
        if q <= 9:
            continue
        g = gcd(2, q-1)
        order = q*(q-1)*(q+1)//g
        sizes = {}
        excluded = {}
        for p in sorted(fac(order*e*g)):
            u = p**fac(order).get(p, 0)
            sizes[p] = u*u*p**fac(e*g).get(p, 0)
            loss = 0
            if p == r:
                loss = order//(q+1)
            elif p == 2:
                sign = (-1)**((q-1)//2)
                loss = (1+u//2)**2*(q-sign) + (u//2)**2*(q+sign)
            elif u != 1:
                root = q-1 if (q-1) % p == 0 else q+1
                assert root % u == 0
                loss = 2*root//g
            if e % p == 0:
                a = r**(e//p)
                assert a**p == q
                z = a*(a-1)*(a+1)//(g if p != 2 else 1)
                k = a**(p-1) if p == r else u
                loss += z*k*k
            excluded[p] = loss
        mode, start = "all", order
        if q in exact:
            excluded[2] = order-exact[q]
        if q == 16:
            mode, start = "three", exact[q]//3
            assert sizes[2] == start
        elif r > 2 and min((q+i).bit_count() for i in (-1, 1)) == 1:
            mode = "prescribed"
            s = max(x for x in (q-1, q+1) if x.bit_count()==1)
            assert e == 1
            start = s*s
            sizes[r] = 4*s
            if q == 17:
                sizes[3], sizes[17] = 22, 42
                excluded[3], excluded[17] = 8, 64
        if mode != "all":
            del sizes[2], excluded[2]
        have = start - sum(excluded.values())
        y = Rat(16*max(sizes.values()), 5)
        upper = 1+y
        assert y > 5
        for p, v in sizes.items():
            k = min(7, p)
            z = k*Rat(v, y)**(k-1)
            assert 0 < z < 1
            upper += y*(z + 1/(z**(-k)-1))/k
        assert 0 < upper < have
        all_fields.append([q, mode, str(have), str(y), (have-upper)*10**6//have])
    assert len(all_fields)==596 and all_fields == data["rows"]
    assert data["lists"] == [4, 5, 7, 8, 9] and data["cutoff"] == 4096
    assert data["counts"] == Counter(row[1] for row in all_fields)
    assert min((row[4], row[0]) for row in all_fields) == (3495, 16)
    q = 4096
    # Exact lower/upper bounds in the unbounded range, normalized by q powers.
    a = Rat(q+1, 3)
    b = Rat(5, q-1)+(a*a+2*a+2)/(q*(q-1))
    c = Rat(18, 64)+Rat(27, 64*16)
    lo = Rat((q-1)**2, q**2)-Rat(1, 2)-Rat(q+1, 128*q)
    hi = (1+Rat(6, 10000)+Rat(16, 3)*Rat(5, 8)**10)*Rat(2*(q+1)**2, 5*q*q)
    assert b < Rat(1, 8) and b+c < Rat(1, 2) and hi < Rat(12, 25) < lo
    assert data["large"] == dict(base=str(b), field=str(c), prescribed_lower=str(lo),
                                 prescribed_charge=str(hi))


def cfsg():
    # Independently generate the non-A1 names, orders and OUTER group sizes.
    # At this cutoff the other sporadics start with McL. Small isomorphisms
    # are removed explicitly. See solution.md §22.
    groups = {
        "M11": (7920, 1), "M12": (95040, 2), "M22": (443520, 2),
        "M23": (10200960, 1), "M24": (244823040, 1),
        "J_1": (175560, 1), "J_2": (604800, 2), "J_3": (50232960, 2),
        "HS": (44352000, 2), "2F(4,2)'": (17971200, 2),
    }

    def add(name, size, outer):
        if size < LIMIT:
            assert name not in groups and size >= 60
            groups[name] = (size, outer)

    n = 7
    while factorial(n) < 2*LIMIT:
        add(f"A{n}", factorial(n)//2, 2)
        n += 1
    assert 1024**3 > LIMIT and 2**30 > LIMIT
    for p, f, q in power_list(1024):
        for m in range(3, 10):
            pp = q**(m*(m-1)//2)
            if pp >= LIMIT:
                break
            for sign, form in [(1, "PSL"), (-1, "PSU")]:
                if q == 2 and m <= 4:  # L3(2), L4(2), U3(2), U4(2)
                    continue
                z = gcd(m, q-sign)
                add(f"{form}({m},{q})", pp*prod(q**j-sign**j
                    for j in range(2, m+1))//z, 2*f*z)
        for m in range(2, 7):
            z = gcd(2, q-1)
            order = q**(m*m)*prod(q**(2*i)-1 for i in range(1, m+1))//z
            if (m, q) != (2, 2):
                add(f"PSp({2*m},{q})", order, z*f*(2 if m==2 and p==2 else 1))
            if p != 2 and m>=3:
                add(f"O({2*m+1},{q})", order, z*f)
            if m>=4:
                for s, mark in [(1, "+"), (-1, "-")]:
                    z = gcd(4, q**m-s)
                    order_d = q**(m*(m-1))*(q**m-s)*prod(
                        q**(2*i)-1 for i in range(1, m))//z
                    add(f"O{mark}({2*m},{q})", order_d, z*f*(6 if m==4 and s==1 else 2))
        if p==2 and f>=3 and f%2:
            add(f"Sz({q})", q*q*(q*q+1)*(q-1), f)
        if p==3 and f>=3 and f%2:
            add(f"Ree({q})", q**3*(q**3+1)*(q-1), f)
        if q>=3:
            add(f"G(2, {q})", q**6*(q**6-1)*(q**2-1), f*(2 if p==3 else 1))
        add(f"3D(4, {q})", q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1), 3*f)
    assert 2**24*(2**12-1) > LIMIT and 8**12 > LIMIT
    assert len(groups) == 47
    # Separate count of all possible powers of a minimal normal subgroup.
    power_groups = {n: [] for n in range(2, 5)}
    assert 60**5 > LIMIT
    orders = {k: v[0] for k, v in groups.items()}
    for _, _, q in power_list(1024):
        if q > 4:  # q=5 accounts for A5
            orders[f"L2({q})"] = q*(q*q-1)//gcd(2, q-1)
    for n in power_groups:
        for name, size in orders.items():
            if n*size**n < LIMIT:
                power_groups[n].append(name)
    assert set(power_groups[2]) == {"A7", "PSL(3,3)", "PSU(3,3)", "M11",
        *(f"L2({q})" for q in [5,7,8,9,11,13,16,17,19,23,25,27,29,31])}
    assert set(power_groups[3]) == {"L2(5)", "L2(7)", "L2(8)", "L2(9)"}
    assert power_groups[4] == ["L2(5)"]
    return groups


def simple(rows):
    expected = cfsg()
    assert len(rows)==213 and {x["group"] for x in rows} == set(expected)
    cases = defaultdict(list)
    for row in rows:
        name = row["group"]
        n, o = expected[name]
        assert (int(row["order"]), int(row["outer"])) == (n, o)
        p, k, h, u, b, m = (int(row[x]) for x in
            ("prime", "outer_p", "H", "P", "bad", "max_minimum"))
        assert p in fac(n*o) and 0 <= b < h == n*k
        assert o % k == 0 and u == p**fac(h)[p] == k*p**fac(n).get(p, 0)
        assert u % m == 0 and (p == 2 or m==1)
        if m>1:
            assert row["method"] == "minima" and h-b == u*u//m
        else:
            assert row["method"] in {"cells", "cyclic", "classes", "table"}
        if row["method"] == "cells":
            assert (h-b) % (u*u) == 0
        if row["method"] == "cyclic":
            assert h % b == 0 and b % u == 0
        cases[name,p].append((k, Rat(b,h)))
    failures = {}
    exceptions = {"A8", "PSL(3,4)", "PSL(5,2)", "O+(8,2)"}
    for name, (n, o) in expected.items():
        by_prime = {}
        for p in fac(n*o):
            entries = cases[name,p]
            k = p**fac(o).get(p, 0)
            multiplicities = [k]
            if p==2 and name in exceptions:
                multiplicities = [1, 2, 2, 2, 4] if name=="PSL(3,4)" else [1, 2]
            if p==3 and name=="O+(8,2)":
                multiplicities = [1, 3]
            assert sorted(i for i, _ in entries) == multiplicities
            by_prime[p] = max(a for _, a in entries)
        s = sum(by_prime.values())
        if s>=1:
            failures[name] = s
        if name in {"A7", "PSL(3,3)", "M11"}:
            assert n*(1-s) > 2**(2*fac(n)[2]+fac(o).get(2, 0))
        if name == "PSU(3,3)":
            assert n*(s-by_prime[2])==237
        if name in {"PSp(4,3)", "PSU(4,3)", "PSL(4,3)"}:
            assert n*(s-by_prime[2]-by_prime[3]) in (20,41,119)
        if name == "O+(8,2)":
            rest = s-by_prime[2]-by_prime[3]
            assert dict(cases[name,2])[1]+by_prime[3]+rest<1
            assert rest*n==43242 < (1-Rat(473,512))*2**22
        if name == "J_3":
            assert s == Rat(17693671,25116480)
    assert set(failures)=={"O+(8,2)", "PSU(4,3)", "PSL(4,3)", "PSp(4,3)"}


def abelian_steps():
    # Re-enumerate the possible odd-characteristic factors outside d<=3.
    # h=|R| is at most LIMIT / r^d, so r^4<LIMIT is necessary.
    assert 200**4 > LIMIT and 3**20 > LIMIT
    residual = []
    for r in map(int,primerange(3,200)):
        for d in range(4,20):
            h=(LIMIT-1)//(r**d)
            if h==0:
                break
            if (r==3 and d<=14) or (r==5 and d<=5):
                odd = {p for i in range(1,d+1) for p in fac(r**i-1) if p>2}
                for p in odd:
                    e=next(j for j in range(1,d+1) if pow(r,j,p)==1)
                    assert d//e<p
                continue
            special = (r==5 and d in (6,7)) or (r>=7 and d in (4,5,6))
            assert h < (311040 if special else 5184)
            for p in fac(d):
                if p in (2,r):
                    continue
                e = next(j for j in range(1,p) if pow(r,j,p)==1)
                if d%(p*e)==0 and (60 if special else 1)*p**3<=h:
                    residual.append((r,d,p))
    assert residual==[(5,6,3),(7,6,3)]
    # Verify the single binary joining step for every scalar in (17).
    for l in (3,5):
        family = [set(range(l))-{i} if l==3 else ({0,i} if i else {1,l-1})
                  for i in range(l)]
        for i, t in enumerate(family):
            assert len(t)==2
            for a in range(1,l):
                for j, s in enumerate(family):
                    if {a*b%l for b in t} == s:
                        assert a*i%l == j


def scalar(data):
    # Rebuild Sp by counting symplectic bases, factoring the *whole*
    # projective bound only once per degree. Compare in rational arithmetic.
    def factors(e):
        value = e**2
        for p, a in fac(e).items():
            for j in range(a):
                x = p**(2*j+1)
                value *= x * (p*x-1)
        return {p: p**k for p, k in fac(value).items()}

    def prob(x, b, q):
        return Rat(x, q**b)

    def ceiling(a, b):
        return -((-a)//b)

    m = data["mixed"]
    bad, good = [], []
    for e in range(1, 512):
        odd = [p for p in fac(e) if p%2]
        if not odd:
            continue
        r = 2*prod(odd)+1
        cap = r**(e-1)
        z = 1 + sum(2*h*r**(e-1-ceiling(e,4)) for h in factors(e).values())
        if z>=cap:
            bad.append(e)
        else:
            good.append((Rat(z,cap), e, r))
    assert bad == [3,5,6,7,9,12,18,24,27] == m["exceptions"]
    assert len(good) == 493 == m["coarse_passes"]
    h,e,r = max(good)
    assert [e,r,str(h)]==m["largest_passing_bound"]
    assert 7**128 > 2**231+1
    expected = {}
    for e in [9,18,24,27]:
        a, b = fac(e).get(2,0), fac(e)[3]
        groups = factors(e)
        other = sum(groups[p] for p in groups if p>=5)
        if e==24:
            # Only the two specified projective groups can be active.
            u, v, i, j, other = 2**(2*a), 3**(2*b+1), e//2, e//4, 0
        else:
            u = 2**(1+3*a)
            v = 3**(2*b if e==9 else 4*b-1)
            i = ceiling(e,4)
            j = 2*e//3 if e==9 else i
        z = prob(1,e-1,7)+prob(2*(u+other),i,7)+prob(2*v,j,7)
        assert z<1
        expected[str(e)] = str(z)
    assert expected == m["special"]
    rows = []
    for k,q in [(4,3),(4,5),(5,3),(6,3),(7,3)]:
        e = 2**k
        powers = factors(e)
        del powers[2]
        u = 8 if k==4 else 2**((7*k-3)//3)
        fix = [prob(4**j, e//2-(e//2)//2**j,q) for j in range(1,k//2+1)]
        assert max(fix) == fix[0]
        a = prob(2*e*e*u,e//2,q)+(u-int(k!=7))*fix[0]
        if (k,q)==(4,3):
            min_gap = min(ceiling(e*(p-1),2*p) for p in powers if p!=q)
            assert min_gap == 7
            b = sum(prob((h-1)//(p-1),min_gap,q) for p,h in powers.items() if p!=q)
        elif k==7:
            assert prod(powers.values()) < 2**(k*(k+1))
            b = prob(2**(k*k+k+1),ceiling(e,3),q)
        else:
            b = prob(2*sum(powers.values()),ceiling(e,3),q)
        total = a+b+prob(1,e-1,q)
        assert total<1
        if k<7:
            rows.append([k,q,u,str(a),str(b),str(total)])
        else:
            assert str(total)==data["binary"]["m7"] and 2**16 < 3**42
    assert rows==data["binary"]["small"]


def odd_nilpotent(data):
    # Evaluate bounds after normalizing by |V|, grouping the contributions
    # in the opposite order. Get Sp orders from the generic formula.
    check = {}
    for d in (3,5,7,9,11):
        p,k = next(iter(fac(d).items()))
        order = p**(k*k)*prod(p**(2*j)-1 for j in range(1,k+1))
        sp = 2**fac(order)[2]
        involutions = 1 if k==1 else 3+8
        for op,hp in product((False,True),repeat=2):
            q = 324 if op else (25 if hp else 7)
            loss = Rat(q+6,6*q**d)
            loss += Rat(3*(d*d-1),2*q**ceiling(2*d,3))
            loss += Rat(involutions,q**ceiling(d,3))+Rat(involutions,q**ceiling(d,2))
            if op:
                loss += Rat(d*d,q**(d-ceiling(d+1,3)))
            size = Rat(sp,3*q**(d-1))
            if hp:
                root = {25:5,324:18}[q]
                assert root**2==q
                size *= root
                loss += Rat(sp*(root+1),root**d)
            row = [loss+2*size]
            if not hp:
                row.append(2*loss+size+Rat(d*d,2*q**(d-1)))
            assert max(row)<1
            check[d,q,op,hp] = list(map(str,row))
    assert len(data["small"])==len(check)==20
    assert {(d,q,op,hp):x for d,q,op,hp,x in data["small"]}==check
    assert Rat(data["tail"]) == Rat(15**3*(4*49+28+9),7**7)<1
    # Check directly that every involution of a Sylow of GL2(3)
    # occurs with the claimed support. Use ordinary matrices over F3.
    def mult(a,b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%3
                     for i,j in product(range(2),repeat=2))
    ident = (1,0,0,1)
    gen = ((1,2,1,1),(1,0,0,2))
    mat = [ident]
    for h in mat:
        for y in gen:
            if (z:=mult(h,y)) not in mat:
                mat.append(z)
    assert len(mat)==16
    sizes = []
    for a,b,c,d in mat[1:]:
        h = a,b,c,d
        if mult(h,h)==ident:
            sizes.append(sum(((a*x+b*y)%3,(c*x+d*y)%3)!=(x,y)
                             for x,y in product(range(3),repeat=2)))
    assert sorted(sizes)==data["lists"]["binary_moved"]
    pairs = []
    for t in range(7):
        sizes = [len({min(x,7-x) for x in range(1,7) if (x+t)%7 in orbit})
                 for orbit in ({1,2,4},{3,5,6})]
        assert min(sizes)>=2
        pairs.append(sorted(sizes))
    assert pairs==data["lists"]["seven"]


def ceiling(a,b):
    q,r = divmod(a,b)
    return q+(r!=0)


def blocks():
    # Small cases of (33), including both estimates for each prime.
    counts=[]
    for r in (7,11,13,17):
        unused = len(set(fac(r-1))-{2,3})
        loss3,orbit = ((2*r-1, 3**(2*fac(r-1)[3])) if r%3==1 else
                       (1,3**fac(r+1)[3]))
        have = r*r-1-(4 if r==7 else 6)*(r-1)-loss3-unused
        assert have>max(orbit,4*2**fac(r-1)[2])
        counts.append(have)
    assert counts[:3]==[11,58,71]
    for r in range(17,30):
        assert r*r-9*r+6>max(4*(r-1),Rat((r-1)**2,4),Rat(r+1,2))
    z=read_json("paired_planes.json")
    assert [z["total"],z["classes"],z["tests"]]==[16952,2579,5902]
    # The GAP orbit computation independently certifies these frequencies.
    assert sorted((int(k),v) for k,v in z["conditional"].items())==[
        (4,12),(8,893),(12,4),(16,1709),(18,10),(20,879),(22,36),(23,2),(24,2357)]


def signed_chain(cert):
    # Generate order-eight and order-128 permutation groups from their
    # invariant partitions, with no recursive tree construction.
    def binary(n):
        return [p for p in permutations(range(n))
                if all((i^j).bit_length()==(p[i]^p[j]).bit_length()
                       for i,j in combinations(range(n),2))]
    def orbit(u,group):
        return {"".join(u[j] for j in p) for p in group}
    def sub(u,group):
        return {p for p in group if all(u[j]==u[i] for i,j in enumerate(p))}
    w4,w8 = binary(4),binary(8)
    assert (len(w4),len(w8))==(8,128)
    s="00011101"
    assert len(orbit(s,w8))==32 and all(
        any(t[j:j+2]=="00" for j in range(0,8,2)) for t in orbit(s,w8))
    assert [t for t in map("".join,product("01",repeat=8))
            if all(b>=a for a,b in zip(s,t)) and sub(t,w8)<=sub(s,w8)]==[s]
    row=sorted({min(orbit(x,w4)) for x in map("".join,product("01",repeat=4))})
    assert len(row)==6
    for i,x in enumerate(row):
        for y in map("".join,product("01",repeat=4)):
            if all(a<=b for a,b in zip(x,y)) and sub(y,w4)<=sub(x,w4):
                assert min(orbit(y,w4)) in row[i:]
    # Every later node joins two inequivalent children, so additional
    # stabilizer factors come only from the four-leaf blocks.
    steps=[]
    while len(row)>1:
        steps.append([len(row[0]),row[0],row[-1],len(row)])
        row=[u+row[-1] for u in row[:-1]]
    z,=row
    a=[z[i:i+4] for i in range(0,128,4)]
    assert a.count("0000")==1 and a[0]=="0000"
    order = 2**z.count("0") * prod(len(sub(u,w4)) for u in a)
    assert order==2**95
    for t in orbit("MFZF",w4):
        for v in map("".join,product("MF",repeat=4)):
            assert (any(x=="F" and y!="F" for x,y in zip(t,v))
                    or sub(v,w4)-sub(t,w4))
    assert cert==dict(rank=128,degree=256,support=z,chain=steps,
                      signed_stabilizer_order=order,nonzero_patterns=16,admissible=[])


def first_odd_failures(d):
    rows=[]
    for i in range(2,20):
        p=2**i-1
        if fac(p)=={p:1}:
            rows.append([p,i,p*i,(p+1)**p*p**(p+1) if p<128 else None])
    assert rows==d["mersenne"]
    assert len(d["sharp"])==2
    for (p,_,_,_),row in zip(rows[:2],d["sharp"],strict=True):
        # Orbit formula grouped by the size of the support. At every
        # intermediate size the stabilizer is a diagonal group.
        assert row["prime"]==p
        w=p**(p+1)
        hist=Counter({w:1, p:p**p})
        for j in range(1,p):
            orbit=p**(j+1)
            assert comb(p,j)%p==0
            hist[w//orbit]+=comb(p,j)//p*orbit
        assert sorted(map(list,hist.items()))==row["stabilizer_histogram"]
        assert row["diagonal_minima"]==p
        assert row["cycle_minima"]==w//(p*p)
        assert row["intersections"]==2**p-1+w//(p*p)
    assert d["orders"]==[[e,5**e*rows[0][-1],3**e*rows[1][-1]]
                         for e in (16,18,20,24,32,36)]
    a=d["block8"]
    total=5**8
    # 126 pure linear involutions plus 32 over rank-three projections,
    # then 16 pairs over the rank-two projection.
    lost=(2*(64-1)+4*8)*5**4 + 16*(5**6+5**2) + 3*5**5 + 5
    assert a["centralizers"]==[64,16,8,8]
    assert a["min_good_at_5"]==total-lost
    assert Rat(a["linear_loss_at_5"])==Rat(lost,total)
    assert 0<Rat(a["slack"])==Rat(total-lost-256*25-3*256*25,total)
    h=read_json("noncore8.json")["full_normalizer_2"]
    assert [h["order"], h["nonfree_vectors"]]==[1024,108001]
    counts=Counter()
    for n, rows in h["involution_fixed_counts"]:
        assert n==sum(k for _,k in rows)
        counts.update(dict(rows))
    assert counts=={1:1,25:4,625:150,15625:4}


def five_cells(data):
    # A 5-Sylow is a labeling by the five field elements modulo Aff(5).
    # A 3-Sylow is determined by its support. For the 2-Sylow use a
    # partition into a singleton and two unnumbered pairs.
    W=tuple(permutations(range(5)))
    def order5(w):
        return min(tuple(w[(a*i+b)%5] for i in range(5))
                   for a in range(1,5) for b in range(5))
    def flag(w):
        return w[4],frozenset(frozenset(w[j:j+2]) for j in [0,2])
    def action(g,h):
        return tuple(g[i] for i in h)
    def inverse(g):
        return tuple(map(g.index,range(5)))
    D=[w for w in W if flag(w)==flag(W[0])]
    cell=defaultdict(list)
    for w in W:
        orbit={flag(action(h,w)) for h in D}
        cell[8*len(orbit)].append(w)
    assert data["cells"]==sorted(cell)==[8,16,32,64] and len(D)==8
    for size,rep in zip(sorted(cell),data["representatives"],strict=True):
        assert len(cell[size])==size and tuple(i-1 for i in rep) in cell[size]
    def translations(c):
        for t in range(len(c)):
            w=list(range(5))
            for i,j in enumerate(c):
                w[j]=c[(i+t)%len(c)]
            yield tuple(w)
    def masks(omega,label):
        result=[]
        for L,R in product(omega,repeat=2):
            covered={g for g in W if label(tuple(g[i] for i in R))==L}
            assert len(covered)*len(omega)==120
            color={}
            for d in D:
                if d not in covered:
                    # Use the largest representative in D for each orbit.
                    color[d]=max(set(action(a,action(d,b)) for a,b in product(
                        translations(L),translations(R))) & set(D))
            result.append((covered,color))
        return result
    three=masks(tuple(combinations(range(5),3)),lambda v: tuple(sorted(v)))
    five=masks({order5(w) for w in W},order5)
    assert (len(three),len(five))==(100,36)
    results=Counter()
    counts=[Counter() for size in cell]
    for (u,a),(v,b) in product(three,five):
        for row,size in zip(counts,sorted(cell),strict=True):
            row[len(set(cell[size])-(u|v))]+=1
        left=set(a)&set(b)
        record=(len(left),len({a[d] for d in left}),len({b[d] for d in left}))
        assert min(record)>=2
        results[record]+=1
    assert [[list(k),v] for k,v in sorted(results.items())]==data["one_side"]
    assert [sorted(map(list,row.items())) for row in counts]==data["unrestricted_histograms"]
    assert data["orders"]==[120**8*128,60**8,2**15] and data["restricted"]==[0,2]
    # Check uniqueness by bottom-up tree types.
    def tree(w):
        if len(w)==1:
            return tuple(w)
        m=len(w)//2
        l,r=tree(w[:m]),tree(w[m:])
        if l is None or r is None or l==r:
            return None
        return tuple(sorted([l,r]))
    word="UABACABA"
    assert data["word"]==word
    assert ["".join(w) for w in product(*("UCBA"["UCBA".index(i):] for i in word))
            if tree(w) is not None]==[word]
    assert data["necessary_words"]==1
    assert data["intersection_order"]==data["permutation_order"]==128


def matching_check(data):
    for q,p in [(7,3),(11,5),(13,3)]:
        m=(q-1)//p
        hist=Counter()
        for a in range(q):
            edge={(pow(x,m,q),pow(x+a,p,q)) for x in range(1,q) if (x+a)%q}
            degrees=tuple(tuple(sorted(Counter(x).values())) for x in zip(*edge))
            assert len(degrees[0])==p and len(degrees[1])==m
            hist[degrees]+=1
        assert [[list(x),list(y),n] for (x,y),n in sorted(hist.items())]==data["incidence"][str(q)]
    def words(n,above):
        if n==1:
            yield (above,)
        else:
            for l,r in permutations(set(range(3))-{above}):
                for u in words(n//2,l):
                    for v in words(n//2,r):
                        yield u+v
    for n,g in zip([2,4,8],data["graphs"],strict=True):
        h=n//2
        assert n==g["leaves"] and len(g["rows"])==g["classes"]
        full=[w for c in range(3) for w in words(n,c)]
        assert len(set(full))==g["free"]==3*2**(n-1)
        # All e-edge matchings by inclusion-exclusion on sibling edges.
        def unrestricted(m,e):
            return factorial(m)//(factorial(m-2*e)*2**e*factorial(e))
        allrows=[sum((-1)**i*comb(h,i)*unrestricted(n-2*i,e-i) for i in range(e+1))
                 for e in range(h+1)]
        assert sum(allrows)==g["matchings"]
        assert sum(c*18**i*6**(h-i) for i,c in enumerate(allrows))==g["instances"]
        # Test all instances on the recorded matching representatives.
        used=[0]*(h+1)
        for matching,multiplicity,total,distinct,minimum in g["rows"]:
            e=len(matching)
            used[e]+=multiplicity
            assert distinct==18**e*6**(h-e) and total==multiplicity*distinct
            avoid=[]
            components=[{2*i,2*i+1} for i in range(h)]
            unmatched=set(range(n))
            for i,j in matching:
                assert i//2!=j//2 and i in unmatched and j in unmatched
                unmatched-={i,j}
                joined=set.union(*(s for s in components if s&{i,j}))
                components=[s for s in components if not (s&joined)]+[joined]
                avoid.append([sum(1<<i0 for i0,w in enumerate(full) if w[i]!=c
                                    and w[j]!=d and w[j]==perm[w[i]])
                              for perm in permutations(range(3)) for c,d in enumerate(perm)])
            for s in components:
                pair=s&unmatched
                if pair:
                    assert len(pair)==2
                    avoid.append([sum(1<<i for i,w in enumerate(full) if w[j]==c)
                                  for j in pair for c in range(3)])
            assert len(avoid)==h
            # Count unions of prohibited words, with no merging of cases.
            def covered(i,mask):
                if i==h:
                    return mask.bit_count()
                return max(covered(i+1,mask|a) for a in avoid[i])
            assert len(full)-covered(0,0)==minimum>0
        assert used==allrows
        assert min(row[-1] for row in g["rows"])==g["minimum"]


def field_bounds(data):
    rows=[]
    for r,f,q in sorted(power_list(243**2),key=lambda t:t[-1]):
        if f==1 or r==2:
            continue
        m=2**fac(q-1)[2]
        s=2**fac(f).get(2,0)
        k=(q-1)//m
        # Count field orbits via the cyclic action on exponent classes.
        fixed=0 if s==1 else gcd(k,pow(r,f//2)-1)
        L=(k-fixed)//s
        B=0
        for p in set(fac((q-1)*f))-{2,r}:
            B+=int(k%p==0)
            if f%p==0:
                d=r**(f//p)
                B+=d*gcd((q-1)//(d-1),p**fac(q-1).get(p,0))
        M=max([1]+[p**a for p,a in fac((q-1)*f).items() if p not in (2,r)])
        safe=(L*s*m-2*B-M+s*m)//(s*m)
        rows.append([r,f,q,m,s,L,B,M,safe])
    assert rows==data["rows"] and len(rows)==76
    assert [a[2] for a in rows if a[-1]<=2]==data["exceptions"]==[9,25,49,81,961,16129]
    cost=Rat(2*39,38**2)
    assert Rat(data["even_tail"])==Rat(2*(243**2-1),3*243**2)-cost-Rat(1,8)-Rat(6*244,15*243)>0
    assert Rat(data["odd_tail"])==Rat(1,2)-Rat(1,243**2)-cost-Rat(3,38**2)>0
    # In C16 : C2, subgroups with Frobenius part are determined by their
    # scalar intersection and a coset whose square lies in the intersection.
    axes=Counter()
    hist=Counter()
    for t in [1,2,4,8,16]:
        angles=range(0,16,t)
        for b in [None]+[i for i in range(t) if 8*i%t==0]:
            reflected={x for x in range(8) if b is not None and (2*x+b)%t==0}
            axes[len(reflected)]+=1
            for v in range(8):
                ok=set(range(8))-reflected
                if v in reflected:
                    ok.update((v+3*j)%8 for j in angles)
                    ok.update((7*v+3*(j+b))%8 for j in angles)
                hist[2*len(ok)]+=6*3
            hist[16]+=3
    assert data["square49"]==dict(subgroups=sum(axes.values()),axes=sorted(map(list,axes.items())),
                                   good=sorted(map(list,hist.items())))



def paired_choice(data):
    # A subgroup H of C4^n is determined by the flag consisting of its
    # image U mod 2 and its intersection V with the squares, plus choices
    # of lifts of a basis of U modulo V. Boxes which miss H+c are good.
    # The only extra good box is the squares if c is in H and V=2H.
    def gaussian(n,t):
        top=prod(2**n-2**j for j in range(t))
        bot=prod(2**t-2**j for j in range(t))
        assert top%bot==0
        return top//bot
    for n,t in zip([1,2,3],data["ratios"],strict=True):
        distribution=Counter()
        groups=0
        for b in range(n+1):
            for a in range(b+1):
                number=gaussian(n,b)*gaussian(b,a)*2**(a*(n-b))
                groups+=number
                missing=2**n-2**a
                if a+b<2*n:
                    distribution[missing]+=number*(2**(2*n-a-b)-1)
                distribution[missing+int(a==b)]+=number
        assert t==dict(pairs=n,subgroups=groups,tests=sum(distribution.values()),
                       boxes=sorted(map(list,distribution.items())))
    # For each direction four shifts on the line lose a point, and
    # (1+h)/(1-h) transports those four shifts to an independent line.
    assert data["opposites"]==[[1,24*8],[2,24*17]]
    d=data["bounds"]
    assert d["planes"]==[[7,"11",9],[11,"112/3",25],[13,"69",36]]
    assert Rat(d["semilinear"])==Rat(125*13+4*625+12*25,125**2)<1
    assert Rat(d["field"])==Rat(127,576)<Rat(3,8)
    assert Rat(d["product_margin"])==Rat(27*6**6,64*7**3)-6-Rat(1,49)>0
    assert d["joins"]==[[p,a,p-1-int(a==2)] for p in [3,5,7] for a in range(3)]


def alternating(data):
    # Count order-p elements by *bottom* blocks. An i-cycle-count
    # permutation on the m blocks moves pi blocks and contributes pi
    # cycles and p^((p-1)i) choices of local rotations. Rotate some
    # remaining blocks independently.
    @lru_cache(None)
    def cycles(n,p,j):
        if j==0:
            return 1
        m=n//p
        return sum(cycles(m,p,i)*p**((p-1)*i)*comb(m-p*i,j-p*i)*(p-1)**(j-p*i)
                   for i in range(j//p+1))
    def cost(n,p):
        total=0
        for j in range(1,n//p+1):
            permutations=cycles(n,p,j)**2
            if p==2 and j>1:
                permutations-=comb(n//2,j)**2
            centralizer=factorial(j)*p**j*factorial(n-p*j)
            total+=permutations*centralizer
        return Rat(total,(p-1)*factorial(n))
    def stats(n):
        G=factorial(n)
        factors=fac(G)
        D=2**factors[2]
        W=max(p**a for p,a in factors.items() if p>2)
        if n in [7,10,12]:
            h=data["forests"][str(n)]
            assert sum(D**2//k*v for k,v in h)==G
            assert h[0]==[1,{7:11,10:22,12:197}[n]]
            B=Rat(h[0][1]*D**2,G)
        else:
            B=1-cost(n,2)
        O=sum(cost(n,p) for p in factors if p>2)
        lhs=(G*B-2*D**2)*(D**2-2*W**2)
        margin=lhs/(G*D**2)-O
        assert margin>0 and D**2>2*W**2
        return [n,D,W,str(B),str(O),str(margin)]
    table=[stats(n) for n in range(7,48) if n not in [8,9]]
    assert table==data["rows"] and len(table)==39
    assert min(Rat(r[-1]) for r in table)==Rat(11,1260)
    def total(p,h,j):
        # Compute by the rising and falling factorials.
        return Rat((p-1)**(2*j-1)*p**j*prod(range(h,h+j))**2,
                   factorial(j)*prod(range(p*(h-j)+1,p*h+1)))
    s=Rat(4,factorial(47))
    for p,row in zip(primerange(2,49),data["tail"]["table"],strict=True):
        p=int(p)
        h=48//p
        a=sum(total(p,h,j) for j in range(1,h+1))
        ratio=Rat(16*p*(p-1)**2*(h+2),(p*h+p+1)**p)
        assert 0<ratio<1
        b=total(p,h+1,h+1)/(1-ratio)
        assert row==[p,h,str(a),str(ratio),str(b)]
        s+=a+b
    assert Rat(data["tail"]["loss"])==s<Rat(73,100)
    assert Rat(data["tail"]["two"])==Rat(2**97,factorial(48))<Rat(1,100)
    assert Rat(data["tail"]["color"])==Rat(49**2*3**48,2**95)<Rat(1,100)
    for n in (8,9):
        x=data["short"][str(n)]
        y=x["three"]
        a=3**fac(factorial(n))[3]
        assert sum(a*a//k*d for k,d in y["cells"])*2==factorial(n)
        assert y["tests"]==sum(t[-1] for t in y["histogram"])==35**2
        assert all(t>0 for _,t in y["histogram"])
        m=[max(row[0] for row,_ in y["histogram"]),max(row[1] for row,_ in y["histogram"]),
           max(sum(row) for row,_ in y["histogram"])]
        assert m==[y["bad"],y["largest"],y["together"]]
        for p in (5,7):
            c=x["cyclic"][str(p)]
            assert sum(t for _,t in c)==factorial(n)//(factorial(n-p)*p*(p-1))
            m.append(max(t for t,_ in c))
        assert m=={8:[28,9,37,4,1],9:[34,12,37,16,2]}[n]
        assert 64-sum(m[-2:])>max(m[0]+7,m[2])
    e=data["independent"]
    h=data["forests"]["9"]
    assert h[0]==[1,11] and sum(128**2//k*v for k,v in h)==factorial(9)
    assert e["nine"]==11*8192-181440+22*81**2-240-42==52732
    m=min([Rat(52732,8192)]+[Rat(factorial(n),s*s)*(Rat(b)-Rat(o))
                               for n,s,_,b,o,_ in table])
    assert Rat(e["smallest"])==m>6
    assert min(Rat(factorial(n),s*s)*(Rat(b)-Rat(o)) for n,s,_,b,o,_ in table)==Rat(1007,128)
    assert Rat(e["per_color"])==Rat(22019,3705)<6
    assert Rat(e["eight"])==Rat(903267380,32203369)<31


@lru_cache(None)
def pair_orbits():
    def normalize(letters):
        return tuple(sorted(tuple(sorted(letters[j:j+2])) for j in range(0,8,2)))
    left=set(map(normalize, permutations(range(8))))
    assert len(left)==105
    # Fix point 8 and its containing triple. The other two triples
    # can be interchanged. Use the full symmetry, not just 3-elements.
    gj=[row for row in permutations(range(8)) if set(row[6:])=={6,7} and
        set(row[:3]) in ({0,1,2},{3,4,5})]
    assert len(gj)==144
    out=[]
    while left:
        a=min(left)
        s={normalize(tuple(g[j] for pair in a for j in pair)) for g in gj}
        assert s<=left
        left-=s
        out.append((tuple(next(1<<i for i,x in enumerate(a) if j in x)
                          for j in range(8)),len(s)))
    return out


@lru_cache(None)
def rank_audit():
    # Work with row spaces on the four variables. Within each node
    # compare consecutive children. Orbit lengths of nonzero differences
    # arise from GL_2(2), the full S_3 acting on the three nonzero vectors.
    ans=[[0]*5 for _ in range(4)]
    def span(rows):
        b={0}
        for x in rows:
            if x not in b:
                b.update([x^y for y in b])
        return tuple(sorted(b))
    def node(x,y,z):
        return span([x[0]^y[0],x[1]^y[1],y[0]^z[0],y[1]^z[1]])
    def total(x,y,z):
        return (x[0]^y[0]^z[0],x[1]^y[1]^z[1])
    def plus(s,t):
        return frozenset(z^w for z in s for w in t)
    for links,size in pair_orbits():
        wsum=0
        for rest in product((1,2,3),repeat=7):
            if next((i for i in rest if i!=1),1)==3:
                continue
            d=(1,)+rest
            w=3 if max(d)==1 else 6
            wsum+=w
            spots=[(l if a!=2 else 0,l if a!=1 else 0) for a,l in zip(d,links,strict=True)]+[(0,0)]
            triples=[spots[n:n+3] for n in (0,3,6)]
            sub=[node(*x) for x in triples]+[node(*(total(*x) for x in triples))]
            sets=[{0}]
            for elem in sub:
                sets.extend([plus(t,elem) for t in sets])
            for i in range(1,16):
                height=i.bit_count()
                dim=len(sets[i]).bit_length()-1
                assert 1<<dim==len(sets[i]) and dim>=height
                ans[height-1][dim]+=w*size
        assert wsum==3**8
    return ans


def linked_tests(data):
    assert data["ternary"]==rank_audit()
    p=27**3
    v=24**3*(24+4)
    # After quotient by P, the free words on one four-block comprise
    # 8^4 products with three phase choices, and 4*8^3 with one zero.
    c=v//27
    assert c==3*8**4+4*8**3
    # A cycle of the blocks fixes exactly the constant orbit triples.
    # On one block, a rotation of three slots fixes 8^2 * 3 classes
    # with full support plus 8 classes missing the other slot.
    assert data["examples"]==dict(order=16*p*5184,affine=25**12*16*p*5184,
        two_core=8,three_core=p,projections=[[3,3],[12,9]],
        good=[p*(c-3*8**2-8)*c**2,p*(c**3-c)],
        three_cosets=[[3*p,16*54],[9*p,16*9],[81*p,16]])
    b=data["bounds"]
    assert Rat(b["tensor"])==(4461*5**17+1)*Rat(1,5**23)<1
    assert Rat(b["field_slack"])==Rat(147,200)-Rat(75,196)-Rat(2,7**6)>0
    assert Rat(b["joint_loss"])==Rat(2**9*11**10+2**18*(11**6+11)+122*11**5,11**15)<Rat(1,2)
    assert set(b["dimensions"])=={"3","7","31"}
    for q in [3,7,31]:
        e=q.bit_length()
        possible=[d for d in range(1,65)
                  if fac(d).get(q,0)>=2 or 2*fac(d).get(2,0)>=e*q or
                  (q in fac(d) and fac(d).get(2,0)>=e)]
        assert b["dimensions"][str(q)]==possible


def sporadic(a, smaller):
    # Raw group data are checked independently in audit_sporadic.g and
    # audit_extensions.g. Combine both certificates and verify the two
    # counting criteria, including the two parity factors in the cell sizes.
    old=set("J_1 J_2 J_3 M11 M12 M22 M23 M24 HS".split())
    both=set("J_2 J_3 M12 M22 HS ON Fi22 Fi24' HN McL He Suz".split())
    all_names=old | set("J4 McL He Suz Ru ON Co1 Co2 Co3 Fi22 Fi23 Fi24' HN Ly Th B M".split())
    assert len(a)==128 and {v["socle"] for v in a}==all_names-old
    table=defaultdict(list)
    for v in smaller:
        if v['group'] in old:
            table[v['group']].append((int(v['order']),int(v['outer']),
                int(v['prime']),int(v['P']),Rat(int(v['bad']),int(v['H']))))
    for v in a:
        table[v['socle']].append((int(v['order']),int(v['outer']),
                int(v['prime']),int(v['P']),
                Rat(int(v['bad_numerator']),int(v['bad_denominator']))))
    assert set(table)==all_names and len(all_names)==26
    margins={}
    for name,rows in table.items():
        n,k,_,d,L=rows[0]
        facts=fac(n*k)
        assert k==1+(name in both) and [r[2] for r in rows]==sorted(facts)
        for m,h,p,q,r in rows:
            assert (n,k)==(m,h) and 0<r<1 and q==p**facts[p]
        w=max(r[3] for r in rows[1:])
        o=sum(r[4] for r in rows[1:])
        D=d*d//k
        if name in ("M12","M22"):
            assert D>4*w*w and n*(1-L)>2*D
            margins[name]=(n*(1-L)-2*D)*(1-Rat(4*w*w,D))-n*o
        else:
            assert n*(1-L-o)>6*max(D,w*w)
        if name in ("Co2","Fi22"):
            assert n*(1-L)==D*{"Co2":12,"Fi22":100}[name]
    assert margins=={"M12":16365,"M22":95604}
    # y=(5/2)*w^2 for the odd-only bound.
    t=Rat(2,5)
    assert 3*t**2<1 and (1+t*t/((1-t*t)*(1-9*t**4)))/t<4


@lru_cache(None)
def signed_four():
    # Lattice closure, no echelon form. Order coordinates by binary pairs.
    v=list(product(range(3),repeat=4))
    def combine(x,y):
        return tuple((a+b)%3 for a,b in zip(x,y,strict=True))
    d=[frozenset([v[0]])]
    seen=set(d)
    for U in d:
        for t in v:
            if t not in U:
                new=U | {combine(u,t) for u in U}
                new=new | {combine(u,t) for u in new}
                if new not in seen:
                    seen.add(new)
                    d.append(new)
    assert Counter(map(len,d))=={1:1,3:40,9:130,27:40,81:1}
    actions=[]
    for pi in permutations(range(4)):
        if pi[0]//2!=pi[1]//2:
            continue
        for bits in range(16):
            actions.append({x:tuple((-1 if bits>>i&1 else 1)*x[pi[i]]%3 for i in range(4))
                            for x in v})
    assert len(actions)==128
    fixed=[{j for j,x in enumerate(v) if a[x]==x} for a in actions]
    hist=Counter()
    groups=Counter()
    for U in d:
        if any(all(x[i]==0 for x in U) for i in range(4)):
            continue
        ids=[j for j,x in enumerate(v) if x in U]
        H={i for i,a in enumerate(actions) if {a[x] for x in U}==U}
        stabs=[{i for i in H if j in fixed[i]} for j in range(81)]
        kernel=set.intersection(*(stabs[j] for j in ids))
        assert any(stabs[i]&stabs[j]==kernel for i in ids for j in ids)
        groups[len(ids),len(H),len(kernel)]+=1
        total=sum(len(stabs[i]&a)==1 for a in stabs for i in ids)
        assert total>0
        hist[total]+=1
    return dict(supported=sum(hist.values()),
                groups=[[list(k),n] for k,n in sorted(groups.items())],
                free=[list(t) for t in sorted(hist.items())])


def layer_data(d):
    assert d['triples']==signed_four()
    # Field and action counts independently enumerated by audit_layers.g
    assert d['fields']==[[25,[[2,4],[3,56],[4,40]]],
                         [81,[[2,8],[5,32],[6,240],[7,288],[8,80]]]]
    ans=d["affine"]
    assert ans['free_nine']==288
    assert list(map(Rat,ans['boundary']))==[6**3*(Rat(6,2**27)+Rat(1,512)),
                                               10**2*(Rat(6,2**25)+Rat(1,1024))]
    eq=d['equality']
    # Dot-product action from multiplication by X modulo X^3+X+1.
    assert eq['first_block']==[((x>>1) | (4*((x^(x>>1))&1)))-1 for x in range(1,8)]
    assert eq['rank']==49 and eq['fixed']==[8]+[1]*6
    assert eq['orbit']==2**21 and eq['degree']==[6*2**21,6*2**21,2**21]
    assert eq['order']==2**21 * 7**(8+eq['rank'])



def degree_check(d):
    # Each lagrangian has four eigenlines, and nonidentity elements
    # are incident to twelve projective eigenlines apiece.
    lag=(16-1)*(8-2)//6
    fixed4=4*lag
    assert 3*fixed4==15*2*(5+1)
    assert d["edges"]=={"lines":[[1,(5**4-1)//4-fixed4],[4,fixed4]],
                        "free":512-(3*64-2*32),"order":512*12**9*81}
    # Build a second permutation action by generators on ordered triples
    # of ternary strings. Test the modules as products with the weight
    # subspaces constant on blocks and the repetition code.
    rotation = (1,2,0,3,4,5,6,7,8)
    cycle = (3,4,5,6,7,8,0,1,2)
    one = tuple(range(9))
    queue = [one]
    ab = {one: (0,0)}
    while queue:
        g = queue.pop(0)
        t,s = ab[g]
        for u,(v,w) in [(rotation,(t+1,s)),(cycle,(t,s+1))]:
            y = tuple(u[i] for i in g)
            if y not in ab:
                queue.append(y)
                ab[y] = (v%3,w%3)
            assert ab[y]==(v%3,w%3)
    assert len(ab)==81
    stabilizers = Counter()
    totals = defaultdict(lambda: [Counter() for _ in range(5)])
    masks = {i:set() for i in range(8)}
    for v in product(range(2),repeat=9):
        parity = [sum(v[j:j+3])%2 for j in (0,3,6)]
        allbit = sum(v)%2
        bits = allbit + 2*int(len(set(parity))>1)
        bits += 4*int(any(x!=parity[j//3] for j,x in enumerate(v)))
        stab = [ab[g] for g in ab if tuple(v[j] for j in g)==v]
        if bits&3==0:
            stabilizers[len(stab)] += 1
        e = [sum(b==0 for a,b in stab),sum(a==0 for a,b in stab),
             sum((a+b)%3==0 for a,b in stab),sum(a==b for a,b in stab),len(stab)]
        for j in range(8):
            if j&bits==bits:
                masks[j].add(v)
                for z,n in zip(totals[j],e,strict=True):
                    z[n]+=1
    assert stabilizers=={3:54,9:9,81:1}
    assert d["action"]["minima"]==[[3,3],[9,9]]
    expected=[]
    for j in range(8):
        vals=[]
        kernel=[ab[g] for g in ab
                if all(tuple(v[i] for i in g)==v for v in masks[j])]
        sizes=[sum(b==0 for a,b in kernel),sum(a==0 for a,b in kernel),
               sum((a+b)%3==0 for a,b in kernel),sum(a==b for a,b in kernel),len(kernel)]
        for dist,order in zip(totals[j],sizes,strict=True):
            vals.append([order,dist[order]])
        expected.append([len(masks[j]),vals])
    expected.sort()
    assert d["action"]["subspaces"]==expected
    # The two independent reflections have three fixed positions
    # each, their product one. The four-group has four orbits.
    n=512-2*2**6-2**5+2*2**4
    assert d["action"]["words"]==n and d["action"]["classes"]*8==n

    # Compute the incidence polynomial by inclusion-exclusion in each
    # parallel class. For an affine plane and a complementary line
    # they intersect once at a unique translation. Count all cosets
    # directly as sets. Negation exchanges the two regular 3-orbits.
    vec = set(product(range(7),repeat=3))
    O = {v for v in vec if 0 not in v and sum(pow(x,3,7)==6 for x in v)==1}
    assert len(O)==81
    def scale(v,t):
        return tuple(a*t%7 for a in v)
    def plus(v,w):
        return tuple((v[j]+w[j])%7 for j in range(3))
    lines = {frozenset(scale(v,i) for i in range(7)) for v in vec if any(v)}
    planes = {frozenset(plus(v,w) for v in A for w in B)
              for A,B in combinations(lines,2)}
    assert len(planes)==len(lines)==57
    def table(space):
        res = []
        todo = set(vec)
        while todo:
            a=next(iter(todo))
            block={plus(x,a) for x in space}
            res.append(block&O)
            todo-=block
        return res
    rows = {p:table(p) for p in planes}
    cols = {l:table(l) for l in lines}
    hist = Counter()
    for p in planes:
        for l in lines:
            if not l<=p:
                hist.update(81-len(a|b) for a,b in product(rows[p],cols[l]))
    assert d["incidence"]==dict(minimum=min(hist),number=2*sum(hist.values()),
                               counts=[[a,2*v] for a,v in sorted(hist.items())])
    numbers=d["arithmetic"]
    assert numbers["bound"]==5**45*64*81
    assert numbers["affine"]==5**36*numbers["group"]==5**36*2**11*3**13
    assert Rat(numbers["margin"])==1
    assert Rat(numbers["pair"])*5**18==1+2**18+12*5**12
    assert len(numbers["costs"])==5
    budget = {(b,f,h) for b in (9,12,18) for f in (1,2)
              for h in (2,3,4) if 36%(b*f*h)==0}
    for b,f,h,val in numbers["costs"]:
        budget.remove((b,f,h))
        size = (4*256 if b==9 else factorial(b)&(-factorial(b)))*f
        assert Rat(val)<1 and Rat(val)*5**(f*(b-h))==size+1
    assert not budget



def flip_histogram():
    # Independently build the order-16 action by permutations of letters.
    # On each orbit fix transports from a root. After a translation
    # the remaining choices are homomorphisms from the point stabilizer.
    def mul(a,b):
        return tuple(a[j] for j in b)
    def inv(a):
        return tuple(a.index(i) for i in range(len(a)))
    one=tuple(range(9))
    gens=[(1,0,2,3,4,5,6,7,8),(0,1,2,4,3,5,6,7,8),(0,1,2,6,7,8,3,4,5)]
    G=[one]
    for a in G:
        for b in gens:
            t=mul(a,b)
            if t not in G:
                G.append(t)
    assert len(G)==16
    hist=[{frozenset(G):1}]
    todo=set(one)
    sizes=[]
    while todo:
        root=min(todo)
        T={a[root]:a for a in G}
        T[root]=one
        todo-=set(T)
        H=[a for a in G if a[root]==root]
        # Enumerate index-two kernels and the trivial character.
        chars=[]
        for n in (len(H)//2,len(H)):
            for K in combinations(H,n):
                if one in K and all(mul(a,b) in K for a in K for b in K):
                    chars.append(set(K))
        sizes.append(len(chars))
        # For each possible character compute the stabilizer of every word.
        new=[]
        for K in chars:
            records=Counter()
            for bits in product([0,1],repeat=len(T)):
                word=dict(zip(T,bits,strict=True))
                st=frozenset(g for g in G if all(
                    (word[g[j]]==word[j])==(mul(inv(T[g[j]]),mul(g,t)) in K)
                    for j,t in T.items()))
                assert one in st
                records[st]+=1
            for h in hist:
                now=Counter()
                for U,v in records.items():
                    for V,w in h.items():
                        now[U&V]+=v*w
                new.append(now)
        hist=new
    assert sorted(sizes)==[4,4,8,8] and len(hist)==1024
    counts=Counter()
    for h in hist:
        assert sum(h.values())==512
        n=h[frozenset([one])]
        assert n>=32 and n%16==0
        counts[n//16]+=1
    return [[k,v] for k,v in sorted(counts.items())]


def odd_degree(d):
    b=d["bounds"]
    assert b["bound"]==2**6 * 3**4 * 5**48 < 3**56*8**7*7**8
    assert Rat(b["test64"])==Rat(1,8)+Rat(7,64)+Rat(7**6,2**42)<Rat(1,4)
    vals=[Rat(x) for x in b["test67"]]
    assert max(vals)<1
    assert vals[0]*7**6==2+Rat(32,3)+14+32*7**3+81*7**3+56*7
    assert vals[1]==3**5*(Rat(5,49**5)+Rat(4,7**5)+Rat(3,4**5)+Rat(4,18**5))
    assert vals[2]==2**15*(Rat(5,9**15)+Rat(4,3**15)+Rat(3*3**15,7**15))
    val=[]
    for v in range(5,41,2):
        if len(fac(v))!=1:
            continue
        p,a=next(iter(fac(v).items()))
        # 2-adic valuation by lifting the exponent.
        E=fac(p*p-1)[2]*a+fac(factorial(a)).get(2,0)
        T=2**E
        J=T if a>1 else 1
        if v==9:
            J=3+8
        g=Rat(6**v,2)*Rat(3,4)**((v-1)//2)
        cost=1+Rat(7,6)+J*(7**(v-v//3-int(v%3!=0))+7**(v//2))+4*T
        assert g>cost and (6*(g-cost)).denominator==1
        val.append([v,T,J,int(6*(g-cost))])
    assert val==b["test69"] and 3**360>41**18*7**164
    assert (3**9)*41**18>42**18*7**4
    assert 3**49>19+2**76
    assert d["lists"]=={"single":6+3*4,"two":3*4*4,"order":4*8}
    h=d["flips"]
    assert h["counts"]==flip_histogram()
    rank=16*9-10
    assert h["gauged_rank"]==rank and h["rank"]==rank-(9-4)


def tower_check(d):
    # A letter records one triple of zero flags and a triple of even
    # parity. Record its least rotation and the phase of that rotation.
    table=[]
    for z in product((0,1),repeat=3):
        for i,j in product((0,1),repeat=2):
            word=tuple(zip(z,(i,j,i^j)))
            rot=[word[k:]+word[:k] for k in range(3)]
            table.append((z,min(rot),rot.index(min(rot)),len(set(rot))==1))
    types=set()
    hist=Counter()
    minimal=Counter()
    for a,b,c in product(table,repeat=3):
        flags,neck,phase,local=zip(a,b,c)
        zero=sum(map(sum,flags))
        high=len(set(neck))==1
        diff=tuple((s-phase[0])%3 for s in phase[1:]) if high else None
        sig=(flags,local,diff)
        o=3**(zero+sum(local)+int(high))
        hist[o]+=3**(9-zero)
        if o==3 and sig not in types:
            if zero:
                minimal[3]+=1
            elif any(local):
                minimal[9]+=9
            else:
                minimal[27]+=729
        types.add(sig)
    assert min(hist)==3 and sum(hist.values())==d["cosets"]==4**9*64
    assert d["order"]==12**9*5184
    assert d["normalized"]==len(types)
    assert d["minima_normalized"]==9+3+3**2
    assert d["supports"]==[list(t) for t in sorted(minimal.items())]
    assert all(k*v%3**13==0 for k,v in hist.items())
    assert d["double_cosets"]==[[k,k*v//3**13] for k,v in sorted(hist.items())]
    assert sum(v for k,v in d["double_cosets"])==584


def field25_audit():
    # F25=F5[w], w^2=-1-w. The scalar 1+2w has square 2.
    # Count orbits under concrete generators, without computing eigenspaces.
    def elt(a,b):
        return (a%5)+5*(b%5)
    def times(x,y):
        b,a=divmod(x,5)
        d,c=divmod(y,5)
        return elt(a*c-b*d,b*c+a*d-b*d)
    def add(x,y,z):
        return elt(x%5+y%5+z%5,x//5+y//5+z//5)
    roots=[1,5,times(5,5)]
    assert times(roots[-1],5)==1 and times(11,11)==2
    def fourier(v):
        return tuple(add(*(times(roots[i*j%3],v[j]) for j in range(3)))
                     for i in range(3))
    def shear(v,e):
        return v[0],times(v[1],roots[e]),times(v[2],roots[e])
    def two(v):
        yield tuple(times(11,x) for x in v)
        yield fourier(v)
        yield shear(fourier(shear(v,1)),2)
        yield tuple(elt(x%5-x//5,-(x//5)) for x in v)
    def three(v):
        yield v[1],v[2],v[0]
        yield times(v[0],5),v[1],v[2]
    result=[]
    for gens,order in [(two,128),(three,81)]:
        V={v:tuple(gens(v)) for v in product(range(25),repeat=3)}
        def orbit(key,neighbors):
            seen={key}
            pending=[key]
            while pending:
                for w in neighbors(pending.pop()):
                    if w not in seen:
                        pending.append(w)
                        seen.add(w)
            return seen
        basis=tuple(tuple(int(i==j)*x for i in range(3))
                    for x,j in product((1,5),range(3)))
        assert len(orbit(basis,lambda b:zip(*(V[x] for x in b))))==order
        todo=set(V)
        counts=Counter()
        while todo:
            cloud=orbit(next(iter(todo)),V.get)
            assert cloud<=todo and order%len(cloud)==0
            counts[len(cloud)]+=len(cloud)
            todo-=cloud
        result.append(counts[order])
    assert result==[25**3-1417,13608]
    return result


def refined_check(d):
    cert=d["bounds"]
    small=cert["six_gaps"]
    degrees=sorted(q for r,j,q in power_list(41) if r>2 and q>=5)
    assert [row[0] for row in small]==degrees
    for v,m,i,w in small:
        p,a=next(iter(fac(v).items()))
        b=fac(p*p-1)[2]*a+sum(fac(u).get(2,0) for u in range(1,a+1))
        assert m==2**b and i==(1 if a==1 else 11 if p**a==9 else m)
        s=2*27**((v-1)//2)
        assert 6*s==w+6*i*(6**(v-v//3-(v%3!=0))+6**((v-1)//2))+13+24*m
        assert w>0
    assert 6**164*41**18*729<64*27**120 and 6**4*42**18<41**18*27**3
    assert [t[0] for t in cert["semilinear_costs"]]==[5,7,9]
    for n,N,s in cert["semilinear_costs"]:
        assert N==next(row[1] for row in small if row[0]==n)
        num=25+2*N*25**(2*n//3)+4*N*25**((n+1)//2)//3
        c=Rat(s)
        assert c*25**n==num+Rat((4*N*25**((n+1)//2))%3,3)
        assert 24*c*5**n<11*4**n
    for v,y in [(9,1),(11,Rat(11,24))]:
        assert y**3*4**(3*v)>Rat(21,10)**3*v**9*5**v
    assert [t[:3] for t in cert["pair_gaps"]]==[
        [7,3,16],[7,4,128],[11,4,512],[3,6,16]]
    for q,n,j,gap in cert["pair_gaps"]:
        assert q**n-q-gap==(q+1)*2*(j+2) and gap>0
    assert cert["regular_25"]==24**3-8*3**3
    assert Rat(cert["loss_25"])==1+Rat(25,6)+650+3000+256
    assert 11*cert["regular_25"]>24*Rat(cert["loss_25"])
    for x in read_json("odd_degree.json")["bounds"]["test67"]:
        assert Rat(x)<Rat(4,5)
    # Count midpoints of unordered pairs in the regular set at seven.
    triples=[v for v in product(range(1,7),repeat=3)
             if 0<sum(x in {1,2,4} for x in v)<3]
    assert len(triples)==162
    mid=Counter(tuple(4*(x+y)%7 for x,y in zip(a,b))
                for a,b in combinations(triples,2))
    assert len(mid)==343 and min(mid.values())>=8
    assert d["seven"]==[list(t) for t in sorted(Counter(mid.values()).items())]
    s=[]
    for p,hmax in [(3,4),(7,2),(31,1),(127,1)]:
        for h in range(1,hmax+1):
            q=(p+1)**(p**h)
            z=q-1
            for _ in range(h+1):
                assert z%p==0
                z//=p
            assert z%p
            f=gcd(z,(p+1)**(p**(h-1))-1)
            n,k=divmod(z-f,p**h)
            assert not k and n>=2
            s.append([p,h,n])
    assert d["labels"]==s
    # There are p^(h-1) disjoint bottom p-tuples. Their two patterns
    # have opposite types. They give disjoint surviving generators.
    pats=[]
    for p,m in [(3,5),(7,3),(31,2)]:
        for h in range(1,m+1):
            n=p**(h-1)
            col=[sum((i//p**j)%p!=0 for j in range(h-1))%2 for i in range(n)]
            assert len(col)==n
            for level in range(h-1):
                for k in range(0,n,p**(level+1)):
                    assert len(set(col[k:k+p**(level+1):p**level]))==2
            def survivors(colors):
                return {("rotation" if bit else "omitted",j)
                        for j,bit in enumerate(colors)}
            x,y=survivors(col),survivors([1-b for b in col])
            assert len(x)==len(y)==n and not x&y
            pats.append([p,h,len(x),len(y),len(x&y)])
    assert d["patterns"]==pats
    # The local sign plus constant code is RM(1,3) punctured at zero.
    # A zero set of size ≤2 misses its distance 3, on each block.
    weights=Counter(sum(((x&u).bit_count()+c)%2 for u in range(1,8))
                    for x,c in product(range(8),range(2)))
    assert weights==Counter({0:1,3:7,4:7,7:1})
    # Use the signed Frobenius on the F3 axes of F9=F3[i].
    # A fixed projective axis forces a diagonal sign matrix.
    signs=list(product((1,-1),repeat=2))
    assert d["smaller_orbits"]==dict(quotient=7*(7-4),good_lists=6+3*4,
                            scalar_counts=[len(signs),len(signs),sum(a==b for a,b in signs)])


def audit_gap(name,prefix):
    # The file must have been generated by the independent GAP computation
    # (verify.py --only groups). No model or input table passed in from Python.
    lines=Path("audit_"+name+".log").read_text(encoding="utf-8").splitlines()
    assert lines[-1]==name+" checks passed"
    return [json.loads(l[len(prefix):]) for l in lines if l.startswith(prefix)]


def adaptive_check(d):
    a=d["tensor"]
    assert d["plane"]==[[[0,i],9,3] for i in range(1,4)]
    assert audit_gap("adaptive","subgroups by order ")==[a["orders"]]
    assert audit_gap("adaptive","nonregular subgroups ")==[a["nonregular"]]
    assert audit_gap("adaptive","small subgroups ")==[
            [[[h,b],k] for h,b,k in a["small_counts"]]]
    assert audit_gap("adaptive","counts by minimum ")==[a["least"]]
    assert audit_gap("adaptive","translated exceptional sets ")==[a["losses"]]
    assert sum(k for h,k in a["orders"])==sum(k for n,k in a["least"])==1103
    # Direct weight test for the diagonal bad set and all marginals.
    tests=[]
    for u,v,w in product(range(3),repeat=3):
        if (u,v,w)!=(0,0,0):
            tests.append({j for j,(s,t) in enumerate(product([1,-1],repeat=2))
                          if (u+s*v+t*w)%3==0})
    bad=sum(any(set(j for j,b in enumerate(x) if b)<=s for s in tests)
            for x in product(range(7),repeat=4))
    assert bad==241
    assert 807//3-bad==28>3**3
    assert len(a["losses"])==4
    for n,z,k in a["losses"]:
        assert n<807 and n%3==0 and n//3-z>=80 and 1<=k<=7**4


def graph_check(d):
    # Act directly on flattened 2-by-2 matrices via the two factors,
    # without Kronecker products, array indexing or a point list input.
    q=d["field"]
    assert q in [5,7]
    u,v={5:(0,2),7:(2,3)}[q]
    def rot(a,b):
        # Right action of (-1+i+j+ij)/2 on a row.
        l,r=b,-a
        return (((a+l)*u+(b+r)*v+l-a)*((q+1)//2)%q,
                ((a+l)*v-(b+r)*u+r-b)*((q+1)//2)%q)
    def row(g,x):
        a,b,c,d=x
        return g(a,b)+g(c,d)
    def tr(x):
        a,b,c,d=x
        return a,c,b,d
    def col(g,x):
        return tr(row(g,tr(x)))
    def i(a,b):
        return b,-a%q
    def j(a,b):
        return (a*u+b*v)%q,(a*v-b*u)%q
    def h(a,b):
        return (b-a*u-b*v)%q,(-a-a*v+b*u)%q
    def multiple(x,r):
        return tuple(v*r%q for v in x)
    points=set(product(range(q),repeat=4))
    def normal(x):
        return min(multiple(x,k) for k in range(1,q))
    zero=(0,0,0,0)
    proj={normal(x) for x in points-{zero}}
    assert len(proj)==d["points"]
    orbs=[]
    for x in sorted(proj):
        if x not in proj:
            continue
        by={x}
        for op in [col,row]:
            for a in [i,j]:
                by=by|{normal(op(a,b)) for b in by}
        assert by<=proj
        proj-=by
        orbs.append(by)
    assert not proj and d["inner"]==[list(a) for a in sorted(Counter(map(len,orbs)).items())]
    big=[o for o in orbs if len(o)==16]
    assert len(d["six"])==len(set(d["six"]))==6 and min(d["six"])>=0
    palette=[big[j] for j in d["six"]]
    if q==5:
        assert len(big)==6
    for g,action in [(lambda x:col(h,x),[1,0,3,2,5,4]),
                     (lambda x:row(h,x),[2,3,0,1,5,4]),
                     (tr,[0,2,1,3,4,5])]:
        for a,o in enumerate(palette):
            assert {normal(g(x)) for x in o}==palette[action[a]]
    # Test every vector orbit under the group of odd order.
    bad=set()
    for x in points:
        by={x}
        for op in [row,col]:
            by=by|{op(rot,b) for b in by}|{op(rot,op(rot,b)) for b in by}
        if q==7:
            by={multiple(y,k) for y in by for k in (1,2,4)}
        if len(by)<(27 if q==7 else 9):
            bad.add(x)
    assert len(bad)=={5:49,7:241}[q]
    vals=[]
    for p in palette:
        lifts={multiple(x,k) for k in range(1,q) for x in p}
        # Differences computed digit by digit.
        hits=Counter(tuple((a-b)%q for a,b in zip(x,y)) for x in bad for y in lifts)
        vals.append(len(lifts)-max(hits.values()))
    assert d["minima"]==vals and min(vals)>9


def quaternion_check(d):
    a=audit_gap("quaternion","tensor ")
    assert d["positions"]==a
    assert [t[:2] for t in a]==[[q,2] for q in [5,7,11,13,17,19,23]]+[[5,3]]
    for q,b,h in a:
        assert (q-1)*sum(n*k for n,k in h)+1==q**(2**b)
        assert all(2*8**b%n==0 for n,k in h)
    assert a[-1][-1][-1]==[1024,52]
    b=audit_gap("quaternion","plane ")
    assert [p[0] for p in b]==[7,13,25,49]
    assert [[t["field"],t["linear"],t["full"],sorted(t["minima"])]
            for t in d["planes"]]==b
    for q,g,h,vals in b:
        assert sum(n*k for n,k in g)==sum(n*k for n,k in h)==q*q-1
        assert min(vals)>=9 and len(vals)==(4 if q==25 else 3)
    assert [t["field"] for t in d["graph"]]==[5,7]
    for row in d["graph"]:
        graph_check(row)


def tensor_check(d):
    # Check (87) by clearing all powers, including a range beyond
    # the monotone endpoints. This part does not use the stored gaps.
    def exponent_limit(a,v):
        return ((1<<a)*v+3)//4
    grid=[(2,3,25),(2,5,7),(2,7,7),(3,3,7),(3,5,7),(4,3,7),
          (1,3,343),(1,5,31),(1,9,13),(1,27,7),(6,1,5),(7,1,5)]
    assert [tuple(v[:3]) for v in d["large"]]==grid
    for a,v,q,h,t in d["large"]:
        if v==1:
            u=1
        elif (v==3 and a<4) or (a==2 and v==5):
            u=2**fac(v*v-1)[2]
        elif v==9:
            u=2**(fac(8)[2]+fac(80)[2])
        else:
            u=v**3
        J={1:8,2:8**2*2,3:8**3*2,6:2**(6*3+4)}.get(a,2**((a+1)**2-1))
        A=2**v if v==27 else 3**(a+(v if v>1 else 0))
        if v==9:
            A=3**(a+2**2+2*2)
        assert 5*J*u+4*A==h and h+t==q**exponent_limit(a,v) and t>0,(a,v,q,h,t)
    for a in range(1,12):
        for v in range(1,91,2):
            if v==1 and a<6:
                continue
            P=2**(a*a+2*a)
            A=3**(a+(0 if v==1 else v))
            # Use general orders beyond the initial points.
            if a==1:
                if v in (3,9):
                    continue
                # 3 is the unique possible odd factor at the small fields.
                if set(fac(v))=={3}:
                    assert 3**(1+fac(v)[3]*(2+fac(v)[3]))<=2**v
                    q,A=7,2**v
                else:
                    q=31
            elif a==2:
                P=128
                if v<=5:
                    continue
                q=7
            elif a==3:
                if v==3:
                    continue
                P,q=1024,7
            elif v==1:
                q=5
                if a==6:
                    P=2**22
            else:
                q=7
            assert q**exponent_limit(a,v)>5*v**3*P+4*A
    a=d["mixed"]
    # Recombine involutions using the two alternating eigenspaces.
    def pair(g,h):
        (x,y),(z,w)=g,h
        return x*z+y*w,x*w+y*z
    def fixed(q,left,right):
        return sum(i*j*sum(q**k for k in pair(b,c))
                   for i,b in left for j,c in right if min(pair(b,c))>0)
    binary=[(1,(4,0)),(35,(2,2)),(8,(3,1))]
    little=[(1,(2,0)),(5,(1,1))]
    ternary=[(1,(3,0)),(1,(2,1))]
    # Six times the integer-space budget after zero and scalar exclusions.
    def margin(q,deg,B,J0,group):
        return Rat(6*(q**deg-2-4*J0-group-2*B)-2*q,6)
    out=[]
    for q in (7,13,19):
        B=fixed(q,binary,ternary)+3*((27-1)*q**8+8*27*q**6)//2
        out.append([2,3,q,str(margin(q,12,B,1024*(q-1)//3,243*(q-1)//2))])
    q=7
    B=(2**11+3*(3**8-1)//2)*q**12+3**9*q**9
    out.append([1,9,q,str(margin(q,18,B,2048,3**10))])
    B=fixed(q,little,ternary)+(2*q-1)**3+3*(q**2+9)*q**2
    out.append([1,3,q,str(margin(q,6,B,128,243))])
    assert out==a["rows"] and all(Rat(r[-1])>0 for r in out)
    rho=Rat(4+8*64+81,2*7**5)+Rat(19,2*7**2)+Rat(56,7**3)+Rat(2,7**4)
    rho+=Rat(768*25**2+1280,25**5)
    assert rho==Rat(a["uniform"])<1
    p=d["pure"]
    assert [r[:2] for r in p]==[[3,5],[3,7],[3,7],[4,5],[5,5]]
    assert int(p[0][2])==margin(5,8,5**8-4096*52+13*(5**4-1),4096,27)+Rat(5,3)>0
    q=7
    extra=Rat(2048*(6*25**3+10),25**7)+Rat(56,343**5)
    for i,(n,t) in enumerate([(6**3+8*6-1,8),(63+16+8*8,16)]):
        B=t*(q**3-q)**2+(2*n+39)*q**4
        expected=margin(q,8,B,1024*q,Rat(27*q,2))/q**8-extra
        assert Rat(p[i+1][2])==expected>0
    def inv(a):
        # Choose j disjoint ordered transposition pairs and divide
        # by the 2^j j! orderings, allowing six choices on a fixed plane.
        return sum(factorial(a)//(factorial(a-2*j)*factorial(j)*2**j)
                      *8**j*6**(a-2*j) for j in range(1+a//2))
    assert [inv(k) for k in range(1,6)]==[6,44,360,3216,30816]
    q=5
    for idx in [3,4]:
        a=idx+1
        t=2**a
        J=2**(a*a+2*a); A=3**a
        bound=inv(a)*2*q**(3*t//4)
        if a==4:
            bound=fixed(q,[(48,(3,1))],[(1,(4,0))])
            bound+=192*(q**10+q**6)+2*inv(4)*q**8
        num=2*bound+3*A*q**(3*t//4)+2*(A+1)*q**(t//2)+(2+A)*q
        num+=4*J*(q*q+3)
        assert 1-Rat(p[idx][2])==Rat(num,q**t)<1
    b=d["two"]
    free={q:h[-1][-1]*h[-1][0]*(q-1) for q,a,h in audit_gap("quaternion","tensor ")
          if q>7}
    assert [row[0] for row in b["small"]]==sorted(free)+[25]
    for q,J,T,M,gap in b["small"]:
        assert J==128*2**(fac(q-1)[2]+int(q==25)) and M==9*(q-1)//2
        base=fixed(q,binary,[(1,(1,0))])
        assert T==(free[q] if q!=25 else q**4-base-2*inv(2)*q*q)
        assert 6*J*Rat(gap)==J*(6*T-72*q*q-q-12*J)-6*q**4*M>0
    for q,s,name in [(29,0,"linear"),(49,7,"semilinear")]:
        B=fixed(q,binary,[(1,(1,0))])+(12+(8*44+10 if s else 0))*q*q
        assert Rat(b[name])==q**4-margin(q,4,B,128*q*max(s,1),Rat(9*q,2))<q**4
    q=7
    # Distinguish the two reflection classes over seven by counting
    # how many reflections have each particular scalar square class.
    B=fixed(q,binary,[(1,(2,0)),(5,(1,1))])+241**2
    assert b["pair"]==q**8-margin(q,8,B,4096,27)-Rat(q,3)<q**8
    a=d["one"]
    assert [q for q,c in a["costs"]]==[19,31,121,169,289]
    for q,S in a["costs"]:
        if q>31:
            u=next(i for i in range(11,18) if i*i==q)
            E=(6<<fac(u+1)[2])*q
            B=10*(q-1)+E
            J=16<<fac(q-1)[2]
            A=3*q
        else:
            B,J,A=4*(q-1),16,3*(q-1)
        assert Rat(S)==q*q-margin(q,2,B+2*q-1,J,Rat(A,2))<q*q
    u=19
    assert Rat(a["large"])==Rat(12*(16+6*(u+1))+2+9,6*u*u)+Rat(64*(u+1),u**3)<1
    for r,n,exp in [(11,4,10),(7,6,13),(7,8,17),(7,12,27)]:
        assert (r**n-r)//(r+1)>2**exp+4


@lru_cache(None)
def rebuild_odd_profiles():
    # Work directly with the 60 even permutations. Test regularity by
    # conjugation before comparing the double orbits, with no group imports.
    e=tuple(range(5))
    S=[x for x in permutations(e)
       if not sum(x[i]>x[j] for i,j in combinations(e,2))%2]
    def compose(a,b):
        return tuple(a[i] for i in b)
    def cyclic(a):
        t=e
        ans=set()
        while t not in ans:
            ans.add(t)
            t=compose(a,t)
        assert t==e
        return frozenset(ans)
    gens={cyclic(a) for a in S}
    sub={p:[a for a in gens if len(a)==p] for p in [3,5]}
    sub[2]=[frozenset(x for x in S if x[i]==i and compose(x,x)==e) for i in e]
    assert len(S)==60 and [len(sub[p]) for p in (2,3,5)]==[5,10,6]
    m={(x,y):compose(x,y) for x,y in product(S,repeat=2)}
    inv={x:tuple(x.index(i) for i in e) for x in S}
    def classify(P,Q):
        forbidden={t for t in S if any(a!=e and m[m[t,a],inv[t]] in P for a in Q)}
        sets=defaultdict(set)
        for x in S:
            if x not in forbidden:
                key=min(m[m[u,x],v] for u,v in product(P,Q))
                sets[key].add(x)
        assert len(sets)*len(P)*len(Q)+len(forbidden)==60
        return forbidden,list(sets.values())
    X=[a for P,Q in product(sub[2],repeat=2) for a in classify(P,Q)[1]]
    assert len(X)==75 and all(len(x)==16 for x in X)
    result={}
    for p in [3,5]:
        freq=Counter()
        maximum=0
        margin=60
        for P,Q in product(sub[p],repeat=2):
            bad,colors=classify(P,Q)
            for a in X:
                profile=tuple(sorted([len(a.intersection(z)) for z in colors],reverse=True))
                freq[profile]+=1
                maximum=max(maximum,len(a.intersection(bad)))
                margin=min(margin,min(len(a-bad-z) for z in colors))
        assert maximum==4 and margin==(8 if p==3 else 6)
        result[str(p)]=dict(tests=sum(freq.values()),excluded_at_most=maximum,
                             outside_at_least=margin,
                             profiles=[[list(k),n] for k,n in sorted(freq.items())])
    return result


def verify_odd_profiles(d):
    table,gap=d
    actual=rebuild_odd_profiles()
    assert table=={"4":actual,"5":actual}
    assert gap=={k:val["profiles"] for k,val in actual.items()}
    for p,n in [("3",7500),("5",2700)]:
        assert sum(k for _,k in gap[p])==actual[p]["tests"]==n


def check_odd_profiles():
    lines=Path("audit_groups.log").read_text(encoding="utf-8").splitlines()
    rows={}
    for p in ["3","5"]:
        head="regular profile "+p+" "
        rows[p]=[json.loads(line[len(head):]) for line in lines if line.startswith(head)]
    data=(read_json("psl2_cells.json")["profiles"],rows)
    verify_odd_profiles(data)
    bad=deepcopy(data)
    bad[0]["4"]["3"]["profiles"].pop()
    rejects(verify_odd_profiles,bad)
    bad=deepcopy(data)
    bad[0]["5"]["5"]["outside_at_least"]+=1
    rejects(verify_odd_profiles,bad)
    bad=deepcopy(data)
    bad[0]["4"]["5"]["excluded_at_most"]-=1
    rejects(verify_odd_profiles,bad)
    bad=deepcopy(data)
    bad[1]["3"][0][1]-=1
    rejects(verify_odd_profiles,bad)
    bad=deepcopy(data)
    bad[1]["5"][0][0][0]+=1
    rejects(verify_odd_profiles,bad)


def check_labels(d):
    # audit_groups.g uses GAP orbits on the subspace lattice and computes
    # regular-vector counts by orbit length on the ambient permutation set.
    lines=Path("audit_groups.log").read_text(encoding="utf-8").splitlines()
    assert lines[-1]=="Independent permutation and linear checks passed."
    def gap_rows(key):
        head="signed "+key+" "
        return [json.loads(line[len(head):]) for line in lines if line.startswith(head)]
    orders=gap_rows("subgroup")
    profile=gap_rows("profile")
    summary,=gap_rows("summary")
    order,ns,spaces,faithful,np,nk,distinct,minimum=summary
    assert order==128 and ns==sum(n for k,n in orders)==576
    assert spaces==sum([1,40,130,40,1]) and faithful==33
    assert [min(w for i,s,w,k in profile if i==d) for d in range(2,5)]==[72,54,24]
    totals=Counter()
    for r,s,w,n in profile:
        assert n>0 and (r==4 or s<=2) and 24<=w<=81 and w%s==0
        totals[r,s]+=n
    assert minimum==24 and sum(totals.values())==nk>=np>=distinct>0
    assert d==dict(group_order=order,subgroups=ns,subgroup_orders={str(i):n for i,n in orders},
                   subspaces=spaces,separating_spaces=faithful,invariant_pairs=np,tests=nk,
                   distinct_K=distinct,min_regular_labels=minimum,failures=0,example_failure=[],
                   counts_dim_order_tests=[[*k,v] for k,v in sorted(totals.items())],
                   profile_dim_order_regular_count=profile)


def word_check(d):
    table,=audit_gap("a5words","Word rows ")
    counts,=audit_gap("a5words","U removal ")
    assert d==dict(table=table,minimum=counts[0],sum=counts[1])
    assert [r[0] for r in table]==[2**i for i in range(8)]
    assert sum(r[1] for r in table)==576
    assert all(r[2]==3**4*r[1] for r in table)
    assert sum(sum(r[2:]) for r in table)==50560
    trans,=audit_gap("a5words","Transitive degrees 2 through 7 ")
    assert sum(k for row,k in trans)==36


def token_check(d):
    orbits,=audit_gap("a5tokens","Orbits ")
    counts,=audit_gap("a5tokens","All counts ")
    blocked,=audit_gap("a5tokens","Blocked ")
    tests,=audit_gap("a5tokens","Profiles ")
    assert d==dict(orbits=orbits,counts=counts,blocked=blocked,tests=tests)
    assert sum(n for n,s in orbits)==60 and all(n==2*s for n,s in orbits)
    assert sum(counts)==6*60**2 and counts[0]==blocked[1]==orbits[1][0]**2
    assert sum(blocked)==3600
    assert sum(r[-1] for r in tests)==1800 and min(r[2] for r in tests)==2
    assert all((r[3]>1 or r[0:2]==[2,2]) and (r[4]>1 or r[0:2]==[0,0]) for r in tests)



@lru_cache(None)
def ternary_types():
    # A single forced orbit is equivalent to a single mixed tuple for
    # Cartesian lists. Two varying children already give two different
    # nonconstant multisets. Binary inputs are counted in the same way.
    ct = Counter()
    for m,n,k in product(range(1,16),repeat=3):
        nx = min(2,m.bit_count()*n.bit_count()*k.bit_count()-(m&n&k).bit_count())
        for f in range(16):
            sets=[]
            for z in [m,n,k]:
                if z.bit_count()>1:
                    sets.append(3)
                elif z&f:
                    sets.append(2)
                else:
                    sets.append(1)
            a,b,c=sets
            nb = min(2,a.bit_count()*b.bit_count()*c.bit_count()-(a&b&c).bit_count())
            ct[nx,nb]+=1
    assert ct[0,1]+ct[0,2]+ct[1,2]==0
    return [[*k,v] for k,v in sorted(ct.items())]


def parity_check(d):
    lists,=audit_gap("parity","Lists ")
    ranks,=audit_gap("parity","Ranks ")
    assert len(lists)==8 and sum(a[-1] for a in lists)==3600
    assert min(a[1] for a in lists)>=4 and sum(a[-1] for a in lists if a[0])==576
    assert len(ranks)==15
    for (r,z,n,m,passed,hist),(i,j) in zip(ranks,((a,b) for a in (1,2,3) for b in range(a+1,8))):
        assert (r,z)==(i,j) and n==comb(2**r+z-2,z)
        assert n>=m>=passed==sum(v for _,v in hist)
        if z>=5:
            assert not passed
    # A hyperplane projecting onto both planes has equation a*u=b*v
    # for nonzero linear forms a,b. A chosen leaf functional d on u
    # either equals a (one choice), or is independent from it (two).
    planes=[[4,1,2,3*3*2],[4,2,2,3*3]]
    assert d==dict(palettes=lists,ranks=ranks,mixed=ternary_types(),planes=planes)


def rejects(fn, bad):
    try:
        fn(bad)
    except AssertionError:
        return
    raise AssertionError("a corrupted certificate was accepted")


def main():
    d = read_json("outer_bounds.json")
    line_groups(d)
    bad = deepcopy(d)
    bad["rows"].pop(2)
    rejects(line_groups,bad)
    bad = deepcopy(d)
    bad["rows"][2][4] += 1
    rejects(line_groups,bad)
    with Path("simple_cases.tsv").open(encoding="utf-8") as f:
        rows = list(DictReader(f, delimiter="\t"))
    simple(rows)
    rejects(simple,rows[:-1])
    bad = deepcopy(rows)
    next(v for v in bad if v["method"]=="minima")["max_minimum"]="2"
    rejects(simple,bad)
    bad = deepcopy(rows)
    next(v for v in bad if v["group"]=="O+(8,2)" and v["prime"]=="5")["bad"]="0"
    rejects(simple,bad)
    abelian_steps()
    table = read_json("scalar_bounds.json")
    scalar(table)
    bad = deepcopy(table)
    bad["binary"]["small"][0][-1] = "0"
    rejects(scalar,bad)
    bad = deepcopy(table)
    bad["mixed"]["exceptions"].remove(18)
    rejects(scalar,bad)
    new=read_json("nilpotent_bounds.json")
    odd_nilpotent(new)
    bad=deepcopy(new)
    bad["small"][0][4][1]="1/2"
    rejects(odd_nilpotent,bad)
    blocks()
    h=read_json("obstruction.json")
    signed_chain(h)
    bad=deepcopy(h)
    bad["support"]=bad["support"][::-1]
    rejects(signed_chain,bad)
    m=read_json("core_bounds.json")
    first_odd_failures(m)
    bad=deepcopy(m)
    bad["sharp"][1]["stabilizer_histogram"][0][1]-=1
    rejects(first_odd_failures,bad)
    a=read_json("a5_fiber.json")
    five_cells(a)
    bad=deepcopy(a)
    bad["one_side"][0][-1]-=1
    rejects(five_cells,bad)
    a=read_json("line_lists.json")
    matching_check(a)
    bad=deepcopy(a)
    bad["graphs"][-1]["rows"][1][-1]+=1
    rejects(matching_check,bad)
    a=read_json("semilinear_bounds.json")
    field_bounds(a)
    bad=deepcopy(a)
    bad["rows"].pop(1)
    rejects(field_bounds,bad)
    a=read_json("pair_choices.json")
    paired_choice(a)
    bad=deepcopy(a)
    bad["ratios"][-1]["boxes"][-1][-1]+=1
    rejects(paired_choice,bad)
    a=read_json("alternating.json")
    alternating(a)
    bad=deepcopy(a)
    bad["tail"]["table"][0][3]="1"
    rejects(alternating,bad)
    a=read_json("linked.json")
    linked_tests(a)
    bad=deepcopy(a)
    bad["ternary"][2][3]-=1
    rejects(linked_tests,bad)
    bad=deepcopy(a)
    bad["examples"]["good"][0]+=1
    rejects(linked_tests,bad)
    with Path("sporadic.tsv").open(encoding="utf-8") as f:
        a=list(DictReader(f,delimiter="\t"))
    sporadic(a,rows)
    rejects(lambda x:sporadic(x,rows),a[1:])
    bad=deepcopy(a)
    next(row for row in bad if row["socle"]=="Fi22" and row["prime"]=="2")["bad_numerator"]="1"
    rejects(lambda x:sporadic(x,rows),bad)
    a=read_json("paired_layers.json")
    layer_data(a)
    bad=deepcopy(a)
    bad["triples"]["free"][0][0]-=1
    rejects(layer_data,bad)
    bad=deepcopy(a)
    bad["equality"]["degree"][0]//=2
    rejects(layer_data,bad)
    a=read_json("degree36.json")
    degree_check(a)
    bad=deepcopy(a)
    bad["action"]["subspaces"][2][1][1][0]+=1
    rejects(degree_check,bad)
    bad=deepcopy(a)
    bad["incidence"]["minimum"]-=1
    rejects(degree_check,bad)
    bad=deepcopy(a)
    bad["edges"]["lines"][0][1]+=1
    rejects(degree_check,bad)
    a=read_json("odd_degree.json")
    odd_degree(a)
    bad=deepcopy(a)
    bad["flips"]["counts"][1][1]-=1
    rejects(odd_degree,bad)
    bad=deepcopy(a)
    bad["bounds"]["test69"][8][1]*=2
    rejects(odd_degree,bad)
    a=read_json("tower.json")
    tower_check(a)
    bad=deepcopy(a)
    bad["double_cosets"][0][1]-=1
    rejects(tower_check,bad)
    bad=deepcopy(a)
    bad["supports"][2][1]//=3
    rejects(tower_check,bad)
    a=read_json("refined.json")
    refined_check(a)
    assert field25_audit()==[14208,a["bounds"]["regular_25"]]
    bad=deepcopy(a)
    bad["patterns"][2][-1]=1
    rejects(refined_check,bad)
    bad=deepcopy(a)
    bad["seven"].pop()
    rejects(refined_check,bad)
    bad=deepcopy(a)
    bad["bounds"]["six_gaps"][0][-1]-=1
    rejects(refined_check,bad)
    a=read_json("adaptive.json")
    adaptive_check(a)
    bad=deepcopy(a)
    bad["tensor"]["nonregular"].pop()
    rejects(adaptive_check,bad)
    bad=deepcopy(a)
    bad["tensor"]["losses"][0][1]-=1
    rejects(adaptive_check,bad)
    a=read_json("quaternion.json")
    quaternion_check(a)
    bad=deepcopy(a)
    bad["positions"][-1][-1][-1][-1]+=1
    rejects(quaternion_check,bad)
    bad=deepcopy(a)
    bad["graph"][0]["six"][0]=bad["graph"][0]["six"][1]
    rejects(quaternion_check,bad)
    bad=deepcopy(a)
    bad["planes"][2]["full"].pop()
    rejects(quaternion_check,bad)
    a=read_json("tensor_bounds.json")
    tensor_check(a)
    bad=deepcopy(a)
    bad["large"].pop()
    rejects(tensor_check,bad)
    bad=deepcopy(a)
    bad["mixed"]["rows"][-1][-1]="10/3"
    rejects(tensor_check,bad)
    bad=deepcopy(a)
    bad["two"]["small"][0][2]+=1
    rejects(tensor_check,bad)
    a=read_json("signed_labels.json")
    check_labels(a)
    bad=deepcopy(a)
    bad["profile_dim_order_regular_count"].pop()
    rejects(check_labels,bad)
    bad=deepcopy(a)
    bad["profile_dim_order_regular_count"][3][2]+=2
    rejects(check_labels,bad)
    bad=deepcopy(a)
    bad["counts_dim_order_tests"][0][-1]+=1
    rejects(check_labels,bad)
    a=read_json("a5_words.json")
    word_check(a)
    bad=deepcopy(a)
    bad["table"][6][-1]-=1
    rejects(word_check,bad)
    bad=deepcopy(a)
    bad["table"].pop(1)
    rejects(word_check,bad)
    bad=deepcopy(a)
    bad["minimum"]+=1
    rejects(word_check,bad)
    a=read_json("a5_tokens.json")
    token_check(a)
    bad=deepcopy(a)
    bad["counts"][0]-=1
    rejects(token_check,bad)
    bad=deepcopy(a)
    bad["tests"].pop(1)
    rejects(token_check,bad)
    bad=deepcopy(a)
    bad["orbits"][1][1]+=1
    rejects(token_check,bad)
    a=read_json("a5_parity.json")
    parity_check(a)
    for k in ("ranks","palettes","mixed","planes"):
        bad=deepcopy(a)
        bad[k].pop()
        rejects(parity_check,bad)
    print("Independent: 596 line-group rows, 47 CFSG names, 213 extension rows,")
    print("chief sizes, residual dimensions, 502 mixed degrees, binary estimates,")
    print("20 nilpotent bounds, paired planes, rank 128, Mersenne layers,")
    print("degree-eight normalizers, 3600 S5 tests, simultaneous line lists,")
    print("76 extension fields, 1429 swap cosets, alternating groups to 47,")
    print("uniform tail from 48, rank-nine core, 688905 linked ternary cases,")
    print("26 sporadic socles, 128 additional prime rows,")
    print("paired layers and 129 triple systems,")
    print("dimension 36, 1915998 translated tests over F7,")
    print("1024 signed actions and odd primitive estimates,")
    print("584 double cosets at four alternating layers,")
    print("nine tensor blocks, all 343 shifts at seven, semilinear")
    print("orbits at 25, selected-group and mixed tensor estimates,")
    print("1103 subgroups over seven, 12 quaternion actions,")
    print("576 signed subgroups on four positions, 21600 parity tests and")
    print("15 rank tables, 54000 binary join tests,")
    print("1639 signed minimal stabilizers, label minima 72, 54, 24,")
    check_odd_profiles()
    print("10200 regular A5 comparisons at the odd primes,")
    print("57 rejected negative mutations.")


if __name__ == "__main__":
    main()
