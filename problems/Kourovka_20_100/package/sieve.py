"""Exact divisibility sieve for cyclic factors of arbitrary order.

For a block B compute a common divisor containing every possible bad prime.
There is no cutoff on the primes in this step.  See solution.md for the proof.
"""
from math import gcd, prod, isqrt
from itertools import combinations
from functools import lru_cache
from time import perf_counter
import json
import sys


def perm_vander(B):
    """Glynn's formula with the signs on the power rows. Integer arithmetic."""
    k = len(B)
    assert k and all(x > 0 for x in B)
    # Gray code, keep the row of constant ones positive.
    updates = [tuple(2 * x**i for x in B) for i in range(1,k)]
    terms = [1+sum(col)//2 for col in zip(*updates)] if updates else [1]*k
    result = prod(terms)
    shift = 1 << (k-1)
    for i in range(1,shift):
        t = i & -i
        row = updates[t.bit_length()-1]
        if i & (t << 1):
            terms = [x+y for x,y in zip(terms,row)]
        else:
            terms = [x-y for x,y in zip(terms,row)]
        if i & 1:
            result -= prod(terms)
        else:
            result += prod(terms)
    assert result > 0 and result % shift == 0
    return result // shift


def vander(B):
    return prod(b-a for a,b in combinations(B,2))


def strip(x,lim):
    for i in range(2,lim+1):
        while x % i == 0:
            x //= i
    return x


def prime_factors_small(x):
    factors = []
    for i in range(2,min(10**5, isqrt(x))+1):
        if x % i == 0:
            factors.append(i)
            while x % i == 0:
                x //= i
    if x > 1:
        if isqrt(x) > 10**5:
            return None
        factors.append(x)
    return factors


def residual(B, lim, verbose=False):
    # lim primes are excluded by the hypothesis, not by a sampling cutoff.
    s = strip(perm_vander(B), lim)
    if verbose:
        print('  initial bits',s.bit_length(),flush=True)
    for q in [2,3,5,7,11,13,17,19,23,29]:
        if s == 1 or s <= lim+1:
            break
        # Stop early if all survivors are small and further sieving is pointless.
        if q >= 3 and s < 10**10 and all(p <= 29 for p in prime_factors_small(s)):
            break
        C = [x**q for x in B]
        V = vander(C)
        # A factor already dividing V is retained whether or not it divides P.
        if V % s:
            s = gcd(s, V * perm_vander(C))
        if verbose:
            print('  power', q, 'bits',s.bit_length(), 'residual',s if s.bit_length()<70 else '-', flush=True)
    factors = prime_factors_small(s)
    assert factors is not None, (B,s)
    return factors


def jobs(N):
    # Whole blocks and the last (smallest) block after all other classes.
    for k in range(1,N+1):
        yield list(range(1,k+1)), k
    for k in range(2,N//2+1):
        for t in range(k+1,N+1):
            yield list(range(1,k))+[t], max(2*k,t)


def run(N):
    result = []
    start = perf_counter()
    for B,n in jobs(N):
        factors = residual(B,n+1, len(B)>=16)
        print('k',len(B),'t',B[-1],'n_min',n,'residual',factors,'seconds', round(perf_counter()-start,2),flush=True)
        result.append([len(B),B[-1],n,factors])
    with open('sieve.json','w',encoding='utf-8') as f:
        json.dump(dict(N=N,jobs=result),f,indent=1)


if __name__ == '__main__':
    run(int(sys.argv[1]))
