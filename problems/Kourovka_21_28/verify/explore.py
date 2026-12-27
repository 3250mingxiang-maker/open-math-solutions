"""Exact GL determinant fibres and alternating groups, by weighted subset sums.

Uses only the Python standard library. See solution.md for the cycle-index
derivation. All determinant classes up to n-th powers are tested, including SL.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import factorial, gcd, prod
from functools import cache
import json
from pathlib import Path


@cache
def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@cache
def mobius(n):
    return 1 if n == 1 else -sum(mobius(d) for d in divisors(n) if d < n)


def ramanujan(e, a):
    return sum(d * mobius(e // d) for d in divisors(gcd(a, e)))


def is_prime_power(n):
    p = divisors(n)[1]
    while n % p == 0:
        n //= p
    return n == 1


def gl_factor(q, e, d, m):
    # Factor for irreducibles of degree d, weighted by a determinant
    # character of order e. b[r] is r times a log coefficient.
    b = [F(0)] + [F(sum(mobius(t) * (q ** (d // t) - 1)
                       for t in divisors(d) if r * t % e == 0), d * (q ** (d*r) - 1))
                   for r in range(1, m + 1)]
    w = [F(1)]
    for i in range(1, m+1):
        w.append(sum(b[r] * w[i-r] for r in range(1, i+1)) / i)
    return w


def masses(limit, factor):
    # keys of dp[n] have bit k set iff the parts realize k.
    dp = [{} for _ in range(limit+1)]
    dp[0][1] = F(1)
    for d in range(1, limit+1):
        w = factor(d, limit // d)
        for n in range(limit-d, -1, -1):
            for bits, v in dp[n].items():
                r = bits
                for j in range(1, (limit-n)//d + 1):
                    r |= r << d
                    if w[j]:
                        dest = dp[n+j*d]
                        dest[r] = dest.get(r, 0) + v * w[j]
    return dp


def scan_gl(q, limit):
    fibers = {}
    for e in divisors(q-1):
        if e > limit:
            continue
        dp = masses(limit, lambda d, m: gl_factor(q, e, d, m))
        for n in range(1, limit+1):
            assert sum(dp[n].values()) == int(e == 1)
            if n % e:
                assert not any(dp[n].values())
                continue
            for k in range(1, n//2+1):
                miss = sum((v for r, v in dp[n].items() if not r >> k & 1), F(0))
                for a in divisors(gcd(n, q-1)):
                    key = n, k, a
                    fibers[key] = fibers.get(key, 0) + ramanujan(e, a)*miss
    for (n, k, a), v in fibers.items():
        size = prod(q**n - q**j for j in range(n)) // (q-1)
        assert 0 <= v <= 1 and size % v.denominator == 0
        sl = (a == gcd(n, q-1))
        if sl:
            assert (size // gcd(n, q-1)) % v.denominator == 0
        if n == 2 and q == 3:
            assert v == (F(1, 4) if sl else F(1, 2))
            continue
        assert v >= F(2, 7), (q, n, k, a, v)
        yield dict(q=q, n=n, k=k, exponent_gcd=a, sl=sl, delta=str(v))


def alternating(limit):
    # Ordinary and signed cycle-index coefficients. Multiply by 1+sign
    # to obtain probabilities under the uniform law on A_n.
    def factor(d, m, signed):
        return [F((-1)**((d-1)*j*signed), d**j * factorial(j)) for j in range(m+1)]
    plus, minus = [masses(limit, lambda d, m: factor(d, m, sign)) for sign in (0, 1)]
    for n in range(5, limit+1):
        assert sum(plus[n].values()) == 1 and sum(minus[n].values()) == 0
        for k in range(1, n//2+1):
            v = sum(plus[n][r] + minus[n][r] for r in plus[n] if not r >> k & 1)
            assert (factorial(n)//2) % v.denominator == 0 and F(89, 325) < v <= 1
            yield dict(n=n, k=k, delta=str(v))


def main():
    fields = [q for q in range(2, 65) if is_prime_power(q)]
    rows = [r for q in fields for r in scan_gl(q, 32)]
    alt = list(alternating(48))
    for desc, data in [("all determinant types", rows),
                       ("SL (including GL2(2))", [r for r in rows if r["sl"]]),
                       ("SL k>=2", [r for r in rows if r["sl"] and r["k"] >= 2]),
                       ("alternating subsets", alt)]:
        low = min(F(r["delta"]) for r in data)
        print(desc, len(data), "min", low, [r for r in data if F(r["delta"]) == low][:5])
    print("fields", fields)
    Path("explore.json").write_text(json.dumps(dict(linear=rows, alternating=alt),
                                                separators=(",", ":")) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
