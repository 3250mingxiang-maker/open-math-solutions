"""Integer certificates from determinants with balanced shifts 0,1,2.
No prime bound. Run with assertions enabled. python-flint is optional.
"""
from functools import lru_cache
from math import gcd
from pathlib import Path
from random import Random
from time import perf_counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'localmath'))
try:
    from flint import fmpz_mat, ctx
    ctx.threads = 1
    def determinant(M):
        return int(fmpz_mat(M).det())
except ImportError:
    from sympy import Matrix
    def determinant(M):
        return int(Matrix(M).det(method='domain-ge'))


@lru_cache(None)
def patterns(n):
    """(a, positive exponents, negative exponents, neutral exponent)."""
    m = n // 2
    out = []
    for a in range(m + 1):
        r = m-a
        for i in (range(r+1) if n % 2 else [r]):
            w = '-'*a + '+-'*i + '0'*(n%2) + '+-'*(r-i) + '+'*a
            groups = [tuple(j for j,c in enumerate(w) if c == d) for d in '+-0']
            assert len(w) == n and len(groups[0]) == len(groups[1]) == m
            out.append((a, *groups[:2], groups[2][0] if n%2 else None))
    return out


def permanents(X, targets):
    """Compute several generalized Vandermonde permanents on the same X."""
    m = len(X)
    bound = max(max(J) for J in targets) + 1
    powers = [[x**j for j in range(bound)] for x in X]
    table = {}
    # Expand with the most common exponents left until last.
    freq = [sum(j in J for J in targets) for j in range(bound)]
    @lru_cache(None)
    def rec(J, mask):
        if not J:
            return 1
        j, rem, bits, value = J[-1], J[:-1], mask, 0
        while bits:
            bit = bits & -bits
            bits -= bit
            value += powers[bit.bit_length()-1][j]*rec(rem, mask ^ bit)
        return value
    for J in targets:
        assert len(J) == m
        table[J] = rec(tuple(sorted(J, key=lambda j: -freq[j])), (1<<m)-1)
    rec.cache_clear()
    return table


def one_row(B):
    m = len(B)//2
    pats = patterns(len(B))
    plus = permanents(B[:m], sorted({P for a,P,N,z in pats}))
    minus = permanents(B[m:2*m], sorted({N for a,P,N,z in pats}))
    row = [0]*(m+1)
    for a,P,N,z in pats:
        row[a] += plus[P]*minus[N]*(1 if z is None else B[-1]**z)
    return row


def strip(x, n):
    assert x
    for d in range(2, n+1):
        while x % d == 0:
            x //= d
    return abs(x)


def partitions(B, seed, count):
    r = Random(seed)
    m = len(B)//2
    for _ in range(count):
        w = r.sample(B, len(B))
        yield tuple(sorted(w[:m])+sorted(w[m:2*m])+w[2*m:])


def trial(n, seed=20100, rows=4):
    start = perf_counter()
    m = n//2
    B = list(range(1,n+1))
    M = []
    D = 0
    for order in partitions(B, seed, m+1+rows):
        M.append(one_row(order))
        if len(M)<m+1:
            continue
        d = determinant(M[-m-1:])
        if d:
            D = gcd(D, strip(d,n+1))
        print('n',n,'rows',len(M),'bits',abs(d).bit_length(),'gcd',
              D if D.bit_length()<100 else str(D.bit_length())+' bits',
              'seconds',round(perf_counter()-start,2),flush=True)
        if D==1:
            break
    return D


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for n in range(int(sys.argv[1]),int(sys.argv[-1])+1):
        trial(n)

