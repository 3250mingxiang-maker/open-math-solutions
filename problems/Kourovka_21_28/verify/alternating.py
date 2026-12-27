"""Rational certificates for the bounded ranges in the alternating-group argument.

Run atlas_scan.py first. No test here uses approximate arithmetic for a bound.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import factorial, gcd, isqrt, prod
from functools import cache
from pathlib import Path
import json
from atlas_scan import read_tables

TARGET = F(37, 100)
P = [p for p in range(3, 32768, 2)
     if all(p % j for j in range(3, isqrt(p)+1, 2))]
PRIMES = set(P)


@cache
def partitions(n, lb=1):
    if n == 0:
        return ((),)
    return tuple((d,) + t for d in range(lb, n+1) for t in partitions(n-d, d))


def even_types(n):
    size = factorial(n)
    for part in partitions(n):
        if (n-len(part)) % 2 == 0:
            z = prod(pow(d, part.count(d))*factorial(part.count(d)) for d in set(part))
            assert size % z == 0
            yield part, size // z


def small_primitive(n, composite=False):
    count = total = 0
    for part, weight in even_types(n):
        total += weight
        prime_hit = any(p in PRIMES and p <= n-3 and sum(d % p == 0 for d in part) == 1
                        for p in part)
        nine_hit = 9 in part and n >= 12 and sum(gcd(9,d) != 1 for d in part) == 1
        if prime_hit or (composite and nine_hit):
            count += weight
    assert 2*total == factorial(n)
    return F(count, total)


@cache
def single(n, p):
    # p is odd, so the permutation on the remaining points must be even.
    m = n-p
    a = b = F(1)
    for i in range(1, m//p+1):
        a *= F(p*i-1, p*i)
        b *= F(-1-p*(i-1), p*i)
    return (a + (b if m % p <= 1 else 0))/p


def bonferroni(n, lo):
    primes = [p for p in P if lo <= p <= n-3]
    return (sum(single(n,p) for p in primes)
            - sum(F(1 + int(n-p-r <= 1), p*r)
                  for p in primes for r in primes if p < r and p+r <= n))


def interval(L, lo):
    # Directed integer rounding with denominator D avoids enormous lcm's.
    D = 10**10
    U = 2*L-1
    h = [0]
    for j in range(1, U//lo+1):
        h.append(h[-1] + (D+j-1)//j)
    primes = [p for p in P if lo <= p <= L-3]
    sm = F(sum(D//p for p in primes), D)
    sp = F(sum((D+p-1)//p for p in primes), D)
    error = F(sum((h[U//p-1] + D//2 + p*p-1)//(p*p) for p in primes), D)
    return sm - sp/(L-1) - sp*sp/2 - error


def long(n):
    return sum(F(1,j) for j in range(n//2+1, n+1)) + F((-1)**n, n*(n-1))


@cache
def C(r, t):
    return C(r,t-1) * F(r*t-r+1, r*t) if t else F(1)


@cache
def contribution(a, r):
    return sum(C(r,t) / (r*(a-t)) for t in range((a-1)//2+1))


def upper(a, b):
    # r=b has no independent sign on points outside the affected blocks.
    # If also t=0 the permutation is a full cycle.
    return (sum(contribution(a, r) for r in range(b//2+1,b)) +
            2*contribution(a,b) - (0 if (a*b)%2 else F(2,a*b)))


@cache
def block_types(a, b):
    # An orbit of r blocks supplies r times the parts of a partition of a.
    if b == 0:
        return {()}
    return {tuple(sorted(tuple(r*x for x in p) + tail))
            for r in range(1,b+1) for p in partitions(a) for tail in block_types(a,b-r)}


def exact_block(a, b):
    allowed = block_types(a,b)
    return F(2*sum(w for t,w in even_types(a*b) if t not in allowed), factorial(a*b))


def main():
    for n in range(5,14):
        for a in range(2,n):
            if n % a == 0:
                assert exact_block(a,n//a) >= F(2,5)
    for n in range(8,14):
        v = small_primitive(n,composite=(n==12))
        print("primitive bound", n, v)
        assert v >= F(13,45)
    assert small_primitive(12) > F(89,325)
    _, _, _, maxima = read_tables()
    data = json.loads(Path("atlas_scan.json").read_text(encoding="utf8"))
    small = {}
    for n in range(5,14):
        g = 'A'+str(n)
        rows = [r for r in data if r["group"] == g and r["listed_maximal"]]
        assert set(maxima[g]) == {r["subgroup"] for r in rows}
        vals = {r["subgroup"]:r["delta"] for r in rows}
        assert len(vals) == len(rows)
        v = min(map(F, vals.values()))
        assert v >= F(13,45) and (v == F(13,45)) == (n == 8)
        if n >= 9:
            natural = sum(F((-1)**j,factorial(j)) for j in range(n+1)) - F((-1)**n*(n-1),factorial(n))
            assert v == natural and [h for h,d in vals.items() if F(d)==v] == ['A'+str(n-1)]
        small[g] = vals
        print(g, "distinct maximal labels", len(vals), "minimum", v)
    sm = min((small_primitive(n), n) for n in range(14,32))
    print("isolated primes n=14..31", sm)
    assert sm[0] > TARGET
    mid = []
    for n in range(32,256):
        v, p = max((bonferroni(n,lo),lo) for lo in (3,5,7,11,13,17))
        assert v > TARGET, (n,p,v)
        mid.append((v,n,p))
    print("Bonferroni n=32..255", min(mid))
    dyadic = []
    for e, p in enumerate((17,19,23,29,37,43,59,71),8):
        v = interval(2**e, p)
        assert v > TARGET
        dyadic.append((2**e,p,str(v)))
        print("dyadic", 2**e, "cutoff", p, "lower bound in millionths", int(v*10**6))
    assert min(map(long,range(14,64))) > F(65,100)
    exceptions, good = [], []
    for a in range(3,128):
        for b in range(2,64):
            n = a*b
            if n < 14:
                continue
            v = (long(n) if n < 64 else F(65,100)) - upper(a,b)
            if v <= TARGET:
                assert n <= 31
                v = exact_block(a,b)
                exceptions.append((a,b,str(v)))
            assert v > TARGET
            good.append((v,a,b))
    print("imprimitive pairs", len(good), "least certificate", min(good))
    print("exact exceptional pairs", exceptions)
    output = dict(small=small, bonferroni=[(n,p,str(v)) for v,n,p in mid],
                  intervals=dyadic, blocks_exact=exceptions)
    Path("alternating.json").write_text(json.dumps(output,indent=1)+"\n",encoding="utf8")


if __name__ == "__main__":
    main()
