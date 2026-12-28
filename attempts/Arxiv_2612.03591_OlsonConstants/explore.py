"""Reproduce exhaustive Olson computations and check the returned witnesses.

Use python -B explore.py --last 128 --out census.jsonl after building olson.cpp.
Element IDs use little-endian mixed radix, one cyclic coordinate per factor.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import itertools
import json
import math
import os
import operator
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def groups(n, step=1):
    """All Smith normal forms, omitting ones."""
    if n == 1:
        yield ()
        return
    for a in range(2, n+1):
        if a % step == n % a == 0:
            for rest in groups(n//a, a):
                yield (a, *rest)


def group_tables(factors):
    n = math.prod(factors)
    strides = list(itertools.accumulate(factors, operator.mul, initial=1))
    coords = [tuple(x//s % a for a, s in zip(factors, strides)) for x in range(n)]
    labels = {v: i for i, v in enumerate(coords)}
    plus = [[labels[tuple((x+y) % a for x, y, a in zip(v, w, factors))]
             for w in coords] for v in coords]
    neg = [row.index(0) for row in plus]
    return plus, neg


def recover(reps, plus, neg):
    """Find a uniquely represented sum, then negate exactly its summands."""
    assert len(reps) == len(set(reps)) and 0 not in reps
    assert all(x == neg[x] or neg[x] not in reps for x in reps)
    counts = {0: (1, 0)}
    for j, x in enumerate(reps):
        new = counts.copy()
        for a, (mult, mask) in counts.items():
            b = plus[x][a]
            new[b] = (mult + new.get(b, (0, 0))[0], mask | 1 << j)
        counts = new
    mask = next(mask for mult, mask in counts.values() if mult == 1)
    return sorted(neg[x] if mask >> j & 1 else x for j, x in enumerate(reps))


def verify(factors, A):
    """Independent direct check of every nonempty subset, using coordinate sums."""
    assert len(A) == len(set(A)) and all(0 < x < math.prod(factors) for x in A)
    # Gray code visits all nonempty subsets once, changing one summand each time.
    ds = []
    stride = 1
    for q in factors:
        ds.append([x//stride % q for x in A])
        stride *= q
    running = [0]*len(factors)
    for i in range(1, 1 << len(A)):
        j = (i & -i).bit_length()-1
        sign = -1 if (i >> (j+1)) & 1 else 1
        for k, row in enumerate(ds):
            running[k] += sign * row[j]
        assert any(t % q for t, q in zip(running, factors)), (factors, A, i)


def direct(plus):
    """Unpruned signed search over ordinary subsets, for small-order cross-checks."""
    minima = []
    def walk(start, sums, size):
        if size:
            if size > len(minima):
                minima.append(len(plus))
            minima[size-1] = min(minima[size-1], len(sums)-1)
        for x in range(start, len(plus)):
            shifted = {plus[x][y] for y in sums}
            if 0 not in shifted:
                walk(x+1, sums | shifted, size+1)
    walk(1, {0}, 0)
    return minima


def search(factors, engine, small):
    result = subprocess.run([str(HERE / engine), *map(str, factors)],
                            check=True, text=True, capture_output=True)
    row = json.loads(result.stdout)
    n, d = row['order'], row['maximum']
    assert n == math.prod(factors)
    plus, neg = group_tables(factors)
    row['factors'] = list(factors)
    row['witness'] = recover(row.pop('representatives'), plus, neg)
    assert len(row['witness']) == d
    verify(factors, row['witness'])
    if n <= small:
        ref = direct(plus)
        assert len(ref) == d and ref[:len(row['min_nonempty'])] == row['min_nonempty'], (row, ref)
    return row


def summarize(rows, first, last):
    table = {tuple(r['factors']): r for r in rows}
    assert len(table) == len(rows)
    types = {g for n in range(first, last+1) for g in groups(n)}
    assert set(table) == types, (set(table)-types, types-set(table))
    bad1, bad2, tight, exceptions = [], [], [], []
    for n in range(first, last+1):
        c = table[(n,) if n>1 else ()]['maximum']
        t = math.isqrt(2*n-1)+1
        special = any(25*s*(s+1) == 2*n for s in range(1, t))
        prediction = t-1-int(n % 2 and not special and t*(t-1)//2 > n+1)
        if c != prediction:
            exceptions.append((n, c, prediction))
        for g in groups(n):
            d = table[g]['maximum']
            if d*d >= 2*n:
                bad1.append(g)
            if d > c:
                bad2.append(g)
            if len(g) > 1 and d == c:
                tight.append(g)
    print(f'Orders {first}..{last}, {len(rows)} types, {len(rows)-(last-first+1)} noncyclic, '
          f'{len(tight)} noncyclic ties, {sum(r["trials"] for r in rows)} extension trials')
    print('Erdos violations', bad1, 'Subocz violations', bad2)
    print('Exceptions to large-order cyclic formula (n, actual d, predicted d)', exceptions)
    print('Minimum n for each d in range', {d:min(r['order'] for r in rows if r['maximum']>=d)
          for d in range(1, max(r['maximum'] for r in rows)+1)})
    return not bad1 and not bad2


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--first', type=int, default=1)
    p.add_argument('--last', type=int, default=128)
    p.add_argument('--direct', type=int, default=32)
    p.add_argument('--engine', default='olson.exe' if os.name=='nt' else 'olson')
    p.add_argument('--out', type=Path, default=Path('census.jsonl'))
    p.add_argument('--check', action='store_true', help='Check a previously computed census')
    p.add_argument('--resume', action='store_true')
    args = p.parse_args()
    assert __debug__ and 1 <= args.first <= args.last
    t0 = time.monotonic()
    rows = []
    if args.check or args.resume:
        rows = [json.loads(s) for s in args.out.read_text().splitlines()]
        for row in rows:
            factors = tuple(row['factors'])
            assert math.prod(factors) == row['order'] and len(row['witness']) == row['maximum']
            verify(factors, row['witness'])
            if row['order'] <= args.direct:
                ref = direct(group_tables(factors)[0])
                assert len(ref) == row['maximum'] and ref[:len(row['min_nonempty'])] == row['min_nonempty']
    if not args.check:
        done = {tuple(row['factors']) for row in rows}
        with args.out.open('a' if args.resume else 'w', encoding='ascii') as out:
            for n in range(args.first, args.last+1):
                for g in groups(n):
                    if g in done:
                        continue
                    r = search(g, args.engine, args.direct)
                    rows.append(r)
                    print(json.dumps(r, separators=(',', ':')), file=out, flush=True)
                if n%10==0 or n>=120:
                    print(n, len(rows), round(time.monotonic()-t0,2), flush=True)
    if not summarize(rows, args.first, args.last):
        raise SystemExit(1)


if __name__=='__main__':
    main()
