"""Exhaust the small prime/position blocks left by sieve.py.

Every returned matching is checked in the original residue coordinates.
"""
from itertools import combinations, permutations
from math import comb, prod
import json
from explore import find, prime
from sieve import jobs, perm_vander


def exhaustive(p, B):
    assert prime(p) and 0 < min(B) and max(B) < p
    k = len(B)
    # Track the actual subsets as bit masks. Check both disjointness and coverage.
    table = {x: [x*b % p for b in B] for x in range(1,p)}
    seen = set()
    checks = 0
    for rest in combinations(range(2,p), k-1):
        A = (1,)+rest
        key = sum(1 << a for a in A)
        if key in seen:
            continue
        orbit = {sum(1 << (a*t % p) for a in A) for t in range(1,p)}
        assert key in orbit and not seen.intersection(orbit)
        seen.update(orbit)
        pi = find([table[a] for a in A])
        assert pi is not None, (p, A, B)
        assert sorted(pi) == list(range(k))
        assert len({a*B[j] % p for a,j in zip(A,pi)}) == k
        checks += 1
    assert len(seen) == comb(p-1,k)
    return len(seen), checks


def test_formula():
    for B in ([1], [1,8], [1,2,6], [2,3,7,11], [1,2,3,4,7], list(range(1,9))):
        direct = sum(prod(b**i for i,b in enumerate(P)) for P in permutations(B))
        assert direct == perm_vander(B)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use normal Python, without -O')
    test_formula()
    with open('sieve.json', encoding='utf-8') as f:
        data = json.load(f)
    plan = list(jobs(data['N']))
    assert len(plan) == len(data['jobs'])
    count, reps, exceptions = 0,0,0
    for (B,n), (k,t,m,primes) in zip(plan, data['jobs']):
        assert (len(B),B[-1],n) == (k,t,m)
        for p in primes:
            assert p > n+1
            size, checked = exhaustive(p,B)
            count += size
            reps += checked
            exceptions += 1
            print('k',k,'t',t,'p',p,'sets',size,'orbits',checked,flush=True)
    print('PASS N',data['N'],'blocks',len(plan),'exceptions',exceptions,
          'sets',count,'orbits',reps)
