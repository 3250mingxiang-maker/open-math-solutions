"""Audit the joins in the finite proof and show which argument covers a type.

This program checks indexing, hypotheses at the two cutoffs, and explicit
cyclic witnesses. It does not replace replay of the individual exclusions.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from functools import cache
import gzip
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIRECT = 323
LAST = 4557


def no_duplicates(items):
    assert len(dict(items)) == len(items)
    return dict(items)


def read(file, lines=False):
    path = HERE / file
    text = gzip.decompress(path.read_bytes()).decode() if path.suffix == '.gz' else path.read_text()
    if lines:
        return [json.loads(s, object_pairs_hook=no_duplicates) for s in text.splitlines()]
    return json.loads(text, object_pairs_hook=no_duplicates)


@cache
def partitions(e):
    ways = [1] + [0]*e
    for part in range(1, e+1):
        for j in range(part, e+1):
            ways[j] += ways[j-part]
    return ways[e]


@cache
def number_of_groups(n):
    count = 1
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        count *= partitions(e)
        p += 1
    # Any remaining prime has exponent one.
    return count


def triangle(k):
    return k*(k+1)//2


@cache
def cyclic_data(n):
    """Scan the permissible sizes without taking a square root."""
    k = 0
    while k < n//2 and (k+1)**2 < 2*n:
        k += 1
    special = False
    if n % 2 == 0:
        m = n//2
        terms = [m]
        for h in range(1, k):
            terms.append((h+1)//2 + m*int(h % 2 == 0))
    elif triangle(k) < n:
        terms = list(range(1,k+1))
    elif triangle(k) <= n+1:
        terms = [n-2, 1, *range(3,k+1)]
    else:
        s = 1
        while 25*triangle(s) < n:
            s += 1
        if 25*triangle(s) == n:
            assert k == 5*s+2 and triangle(k) == n+3
            special = True
            q = n//5
            terms = [q, 2*q] + [j*q+h for j in range(5) for h in range(1,s+1)]
        else:
            k -= 1
            terms = list(range(1,k+1))
    assert len(set(terms)) == len(terms) == k and k*k < 2*n
    # Multiplication by a power of two modulo 2^n-1 acts as cyclic shift.
    # Use the positive representative 1,...,2^n-1 even for the full mask.
    mask, modulus = 1, (1 << n)-1
    for a in terms:
        assert 0 < a < n
        rotated = ((mask << a)-1) % modulus + 1
        assert rotated % 2 == 0
        mask |= rotated
    return k, special


def validate_groups(groups, first, last):
    seen = set()
    counts = Counter()
    for n, g in groups:
        assert type(n) is int and first <= n <= last
        assert all(type(x) is int and x >= 2 for x in g)
        assert all(y % x == 0 for x,y in zip(g,g[1:]))
        assert prod(g) == n and g not in seen
        seen.add(g)
        counts[n] += 1
    for n in range(first, last+1):
        assert counts[n] == number_of_groups(n), n


def target(n, g, k):
    d, special = cyclic_data(n)
    assert type(k) is int and k == d+1-int(special and len(g) > 1), (n,g,k)
    assert (k-1)**2 < 2*n
    return special and len(g) > 1


def direct(rows):
    report = {}
    validate_groups(((r['n'],tuple(r['g'])) for r in rows), 1, DIRECT)
    for r in rows:
        n, g, k, method = r['n'], tuple(r['g']), r['k'], r['method']
        target(n,g,k)
        assert method in {'search','small','p-group'}
        assert (method == 'small') == (n <= 5)
        if len(g) < 2:
            assert len(r['lower']) == k-1
        report[g] = (k, 'direct', method)
    return report


def intermediate(table, certificate, jobs):
    assert table['first'] == DIRECT+1 and table['last'] == LAST
    validate_groups(((prod(g),tuple(g)) for g,_,_ in table['proof']), DIRECT+1, LAST)
    plain = defaultdict(list)
    conditional = defaultdict(list)
    paths = {tuple(row[:-1]): row[-1] for row in certificate['paths']}
    for n, m, e in certificate['claims']:
        assert n % e == 0
        plain[n].append((m,e))
    for n, m, e, b in certificate['anchors']:
        assert n % e == 0
        root = paths[n,m,e,0,n,b]
        assert root[:4] == [[2,0],[4,0],[8,0],[16,0]]
        if b > 32:
            assert root[4] == [b-32,0]
        conditional[n].append((m,e,b))
    used = {}
    for r in jobs:
        g = tuple(r['g'])
        assert g not in used
        used[g] = r['m'],r['b']
    report = {}
    for factors,k,reason in table['proof']:
        n, g = prod(factors),tuple(factors)
        target(n,g,k)
        if reason:
            report[g] = (k,'projection',*reason)
            continue
        fits = [(m,e) for m,e in plain[n] if m <= k and e % g[-1] == 0]
        if fits:
            report[g] = (k,'descent',*min(fits))
            continue
        assert g in used, (n,g,k)
        m,b = used.pop(g)
        assert m <= k
        e = min(e for v,e,c in conditional[n] if m == v and b == c and e % g[-1] == 0)
        report[g] = (k,'cube',m,e,b)
    assert not used
    return report


def failed(fun, *inputs):
    try:
        fun(*inputs)
    except (AssertionError, KeyError, ValueError):
        return 1
    raise AssertionError("accepted a broken join")


def mutations(rows, table, cert, jobs):
    tests = failed(direct, rows[:-1])
    tests += failed(direct, [rows[0]]+rows[2:]+[rows[0]])
    tests += failed(direct, [dict(r,k=8) if r['n']==25 and len(r['g'])>1 else r for r in rows])
    # Change the cutoff, drop a boundary order, weaken a strict
    # exception, and round the square case 2*338 = 26^2 the wrong way.
    for broken in [
        dict(table,first=DIRECT+2),
        dict(table,proof=[r for r in table['proof'] if prod(r[0]) != LAST]),
        dict(table,proof=[[g,k+int(prod(g)==375 and len(g)>1),p] for g,k,p in table['proof']]),
        dict(table,proof=[[g,k+int(prod(g)==338),p] for g,k,p in table['proof']]),
    ]:
        tests += failed(intermediate,broken,cert,jobs)
    tests += failed(intermediate,table,cert,jobs[:-1])
    tests += failed(intermediate,table,dict(cert,anchors=[]),jobs)
    tests += failed(intermediate,table,cert,[dict(jobs[0],m=1),*jobs[1:]])
    return tests


def summary(report):
    validate_groups(((prod(g),g) for g in report),1,LAST)
    tally = Counter(reason[1] for reason in report.values())
    assert sum(tally.values()) == len(report)
    print('All orders through',LAST, 'types',len(report),'disjoint count',dict(tally))
    strict = Counter(prod(g) for g,(k,*_) in report.items() if target(prod(g),g,k))
    assert set(strict) == {25*triangle(s) for s in range(1, LAST+1)
                           if 25*triangle(s) <= LAST and triangle(s)%2}
    print('Stricter noncyclic exclusions',sum(strict.values()),'by order',dict(sorted(strict.items())))
    # For larger groups, all remaining m<96 are covered using the two
    # square bounds and the first possible odd order.
    assert 95*95 < 2*(LAST+1)
    assert (LAST+1) % 2 == 0 and triangle(95) <= (LAST+2)+1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, help='show the route for this finite order')
    args = parser.parse_args()
    rows = read('orders.jsonl',True)
    table = read('projection.json')
    cert = read('descent.json.gz')
    jobs = read('cubes.jsonl',True)
    combined = direct(rows) | intermediate(table,cert,jobs)
    summary(combined)
    print(mutations(rows,table,cert,jobs),'changes at the joins rejected')
    if args.order is not None:
        n = args.order
        if not 1 <= n <= LAST:
            parser.error(f"order must be between 1 and {LAST}")
        print('Order',n,'cyclic maximum',cyclic_data(n)[0])
        print('A descent gives m,E. A cube route gives m,E,b.')
        for g,(k,*route) in sorted(combined.items()):
            if prod(g) == n:
                print(g,'exclude size',k,'via',*route)


if __name__ == '__main__':
    main()
