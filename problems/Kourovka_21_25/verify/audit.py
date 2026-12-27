"""Independent arithmetic and coverage checks for the reported results."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def factor(n):
    assert n > 0
    p, out = 2, {}
    while p*p <= n:
        while n % p == 0:
            n //= p
            out[p] = out.get(p,0) + 1
        p += 1
    if n > 1:
        out[n] = 1
    return out


def pp(q):
    return len(factor(q)) == 1


def ordmod(q,r):
    assert gcd(q,r) == 1
    x = q % r
    for i in range(1,r):
        if x == 1:
            return i
        x = x * q % r
    raise AssertionError


def grid():
    by_family = Counter()
    witnesses = Counter()
    specs = set()
    largest = (0,0)
    with open("grid.jsonl") as src:
        for line in src:
            row = json.loads(line)
            spec = tuple(row['spec'])
            assert spec not in specs
            specs.add(spec)
            f,n,q = spec
            assert pp(q)
            p = next(iter(factor(q)))
            N = row['order']
            primes = list(factor(N))
            assert prod(k**e for k,e in factor(N).items()) == N
            assert row['scope'] == 'all' and not row['unresolved']
            expected = list(combinations_with_replacement(primes,2))
            assert [tuple(w['primes']) for w in row['certified']] == expected
            largest = max(largest,(N,spec))
            by_family[f] += 1
            for w in row['certified']:
                assert prod(w['chain']) == N and w['chain'][0] == row['degree']
                r,s = w['primes']
                witnesses['all'] += 1
                witnesses['equal'] += r == s
                witnesses['odd_cross'] += r != 2 and p not in (r,s)
                witnesses['odd_cross_equal'] += r == s and r not in (2,p)
                if w.get('elementary'):
                    witnesses['root_groups'] += 1
                elif max(map(len,w['words'])) == 1:
                    witnesses['cyclic'] += 1
                else:
                    witnesses['commuting'] += 1
    assert len(specs) == 174 and witnesses['all'] == 3014
    print('Grid models',len(specs),dict(sorted(by_family.items())))
    print('Unordered cases',dict(sorted(witnesses.items())))
    print('Largest group order and spec',largest)
    cases = {('L',2,q) for q in range(4,33) if pp(q)}
    for f in ('L','U'):
        for n,bound in [(3,17),(4,5),(5,2),(6,2),(7,2)]:
            cases.update((f,n,q) for q in range(2,bound+1)
                         if pp(q) and (f,n,q) != ('U',3,2))
    cases.update([('S',6,2), ('S',8,2)])
    assert cases <= specs
    print('All',len(cases),'set-aside linear, unitary and symplectic models covered')


def counts():
    cases,orbits,choices,good = 0,0,0,0
    models, rates, mixed = [], [], []
    with open('counts.jsonl') as src:
        for line in src:
            row = json.loads(line)
            spec = tuple(row['spec'])
            models.append(spec)
            N = row['order']
            assert sum(row['nonidentity_class_sizes']) == N-1
            syl = {int(p):k for p,k in row['sylow_counts'].items()}
            assert list(syl) == list(factor(N))
            assert [(w['p'],w['r']) for w in row['pairs']] == list(
                combinations_with_replacement(syl,2))
            for w in row['pairs']:
                p,r = w['p'],w['r']
                assert w['total'] == syl[r] == sum(w['join_orders'].values())
                assert w['good'] == w['join_orders'][str(N)] > 0
                assert all(N % int(h) == 0 for h in w['join_orders'])
                cases += 1
                orbits += w['orbits']
                choices += w['total']
                good += w['good']
                t = Fraction(w['good'],w['total']),spec,p,r,w['join_orders']
                rates.append(t)
                if p != r:
                    mixed.append(t)
    assert len(set(models)) == len(models) == 23
    print('Exhaustive models, cases, normalizer orbits, fixed-first choices, good',
          len(models),cases,orbits,choices,good)
    print('Lowest success fraction',min(rates))
    print('Lowest mixed success fraction',min(mixed))


def arithmetic():
    # Small-bound audit, independent of proof by inequalities for the infinite tails.
    assert 1 - 3*Fraction(16,81)*Fraction(32,23) > Fraction(1,6)
    assert Fraction(18,19)*19**2 > 24*Fraction(20,19)**6*3*Fraction(19,18)
    assert all(a*a*8 <= 9*(2**a) for a in range(1,257))
    for n in range(3,257):
        for e in range(1,n+1):
            t = (n+2*max(e,2)-1)//(2*max(e,2))
            c = n - max(e,2)*t
            assert 2*t <= n and 0 <= 2*c <= n
            assert max(e,2)+(c>0) >= 3
            if n % e == 0 and 1 < e < n:
                assert c >= e
                if e == c == 2:
                    assert n in (4,6)
            if e == 1 and n >= 9 and n%6 == 3:
                t += t%3 == 0
                assert t%3 and 0 < n-2*t <= n//2
        if len(factor(n)) == 1 and next(iter(factor(n))) == n:
            q = 19 if n == 3 else (3 if n < 11 else 2)
            assert Fraction((n-1)**2,q**(n-1)) <= Fraction(16,81)
            assert q**(n-2)*(q-1)-1 > n*n
            if n >= 5:
                assert q**((n-1)*(n-2)) > 96*n*Fraction(3,2)**(2*n)
            for sign in (1,-1):
                l = (q**n-sign**n)//(q-sign)
                assert (q-sign)*q**(n*n) > 24*(q+1)**(2*n)*n*l
    for b in (2,3,5,7,11):
        for q in range(2,18):
            if not pp(q):
                continue
            for sign in (1,-1):
                if sign == -1 and b==2:
                    continue
                l = (q**b-sign**b)//(q-sign)
                if not (b==2 and q%2 or (sign,b,q)==(-1,3,2)):
                    assert any(ordmod(sign*q,r)==b for r in factor(l))
                D = q**(b*(b-1)//2)*prod(q**i-sign**i for i in range(1,b+1))
                assert (D > b*(q**b-sign**b)) == ((b,q)!=(2,2))
    for m in range(2,257):
        for k in range(1,m+1):
            t = (m+2*k-1)//(2*k)
            c = m-t*k
            assert 0 <= 2*c <= m and t <= m
            if 3*k <= m or 2*k == m:
                assert c >= k
                if k==1 and m>=4:
                    assert c>=2
            elif 2*k < m < 3*k:
                assert c < k
                for h in range(1,m+1):
                    if m%h <= k:
                        t2 = (m-k+h-1)//h
                        assert 0 <= m-h*t2 <= k and t2 <= 2*k
                    else:
                        assert m < 2*h and h < m-k
            for b in factor(m):
                if k % b and b > 2 and (b-1) % (2*k) == 0:
                    assert m//k > 1 + m//(b*k)
    for p,lo in [(2,3),(3,3)]:
        for a in range(lo,40,2):
            q = p**a
            u,v = q-isqrt(p*q)+1, q+isqrt(p*q)+1
            assert gcd(u,v)==gcd(u*v,2*p*(q-1))==1
            if p==3:
                assert gcd(u*v,q+1)==1
            for b in factor(a):
                q0=p**(a//b)
                bound=q0*q0+1-(q0 if p==3 else 0)
                assert bound<u or (p,q,q0,bound,u)==(2,8,2,5,5)
                if bound==u: assert q0**2*(q0-1)*(q0**2+1)==4*u
    print('Arithmetic checks passed through dimension/rank 256 and the listed finite ranges')


if __name__ == '__main__':
    grid()
    counts()
    arithmetic()
