"""Audit coverage, provide cyclic lower witnesses, and optionally compute exact maxima.

The upper-bound proofs are reproducible searches, not independently checkable proof
certificates. This script separately checks the table shapes and all lower witnesses.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
import math
from pathlib import Path
import time
from cuda_search import GPU, lower_ladder, prove, target
from explore import groups, verify


def read(path):
    return list(map(json.loads, Path(path).read_text(encoding='ascii').splitlines()))


def table(path, first, last):
    rows = read(path)
    t = {tuple(r['factors']): r for r in rows}
    required = {g for n in range(first, last+1) for g in groups(n)}
    assert len(t)==len(rows) and set(t)==required, (path, required-set(t), set(t)-required)
    assert all(math.prod(g)==r['order'] for g, r in t.items())
    return t


def cyclic_witness(n, k):
    if n % 2 == 0:
        return sorted([(i+1)//2 + (n//2 if i%2==0 else 0) for i in range(k)])
    if k*(k+1)//2 < n:
        return list(range(1,k+1))
    if k*(k+1)//2 <= n+1 and n>=7:
        return [1, *range(3, k+1), n-2]
    s = next(s for s in range(1, k) if 25*s*(s+1)==2*n)
    return sorted([n//5, 2*(n//5)] + [i+j*(n//5) for i in range(1,s+1) for j in range(5)])


def check_upper(r, goal):
    assert r['target']==goal and r['bad'] is None
    assert r['bounds']==lower_ladder(r['order'], goal)
    assert len(r['counts'])==len(r['trials'])==goal+1 and r['counts'][-1]==0
    assert all(0<=r['counts'][i]<=r['trials'][i] for i in range(3,goal+1))


def complete(gpu, big, outfile):
    # Each skipped size was excluded by a separate full search. The first successful
    # trial gives an explicit lower witness checked with ordinary group arithmetic.
    prior = read(outfile) if outfile.exists() else []
    seen = {tuple(r['factors']) for r in prior}
    todo = sorted((g for g in big if g not in seen and len(g)>1),
                  key=lambda g: (math.prod(g), len(g), g))
    with outfile.open('a',encoding='ascii') as dest:
        for g in todo:
            upper = big[g]['target']
            attempts = []
            start = time.monotonic()
            for d in range(upper-1, 2, -1):
                r = prove(gpu, g, d)
                if r['bad'] is not None:
                    assert r['bad']['size']==d
                    row = dict(factors=list(g), order=math.prod(g), maximum=d, echelon=gpu.echelon,
                               witness=r['bad']['witness'], exclusions=attempts)
                    print(json.dumps(row, separators=(',',':')), file=dest, flush=True)
                    print(g, d, upper-1-d, round(time.monotonic()-start, 3), flush=True)
                    break
                check_upper(r,d)
                attempts.append(r)
            else:
                raise ValueError(g)


def audit(args):
    little = table('census.jsonl', 1, 128)
    gpu1 = table('gpu_cross.jsonl', 6, 128)
    gpu2 = table('gpu.jsonl', 129, min(args.last,192))
    if args.last>192:
        gpu2.update(table('wide.jsonl',193,args.last))
    for g, r in little.items():
        d = r['maximum']
        assert len(r['witness'])==d
        verify(g, r['witness'])
        assert d*d < 2*r['order'] and d <= little[(r['order'],) if g else ()]['maximum']
        if r['order']>=6:
            check_upper(gpu1[g],d+1)
            assert len(gpu1[g]['lower'])==d
            verify(g, gpu1[g]['lower'])
    for g, r in gpu2.items():
        check_upper(r, target(r['order']))
        assert (r['target']-1)**2 < 2*r['order']
    full = {g: (r['maximum'],r['witness']) for g,r in little.items()}
    for n in range(129,args.last+1):
        d = gpu2[(n,)]['target']-1
        A = cyclic_witness(n, d)
        assert len(A)==d
        verify((n,), A)
        full[(n,)] = (d,A)
    if args.exact.exists():
        for r in read(args.exact):
            g, d = tuple(r['factors']), r['maximum']
            assert g in gpu2 and g not in full and r['order']==math.prod(g)
            assert d==len(r['witness']) and d<gpu2[g]['target']
            verify(g,r['witness'])
            needed = list(range(gpu2[g]['target']-1, d, -1))
            assert len(needed)==len(r['exclusions'])
            for u, k in zip(r['exclusions'], needed):
                assert tuple(u['factors'])==g and u['order']==r['order']
                check_upper(u,k)
            full[g] = (d,r['witness'])
    gtypes = [g for n in range(1,args.last+1) for g in groups(n)]
    print('Types',len(gtypes),'noncyclic',len(gtypes)-args.last,'exact',len(full))
    print('GPU repeated types',len(gpu1),'new types',len(gpu2),'new upper trials',
          sum(sum(r['trials']) for r in gpu2.values()))
    print('Both comparisons PASS, all orders 1..'+str(args.last))
    ties = [g for g in full if len(g)>1 and full[g][0]==full[(math.prod(g),)][0]]
    print('Noncyclic ties for known maxima',len(ties))
    print('Remaining types without exact maximum', [g for g in gtypes if g not in full])
    print('Least order for each realizable size',
          {d:min(math.prod(g) for g in full if full[g][0]>=d)
           for d in range(1,max(pair[0] for pair in full.values())+1)})
    with Path('verified.jsonl').open('w',encoding='ascii') as out:
        for g in gtypes:
            n = math.prod(g)
            d, A = full.get(g,(None,None))
            k = d+1 if d is not None else gpu2[g]['target']
            assert k<=full[(n,) if n>1 else ()][0]+1
            r = dict(order=n, factors=list(g), olson_upper=k, olson_exact=d is not None, witness=A)
            print(json.dumps(r,separators=(',',':')), file=out)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--last',type=int,default=192)
    parser.add_argument('--exact',type=Path,default=Path('noncyclic.jsonl'))
    parser.add_argument('--complete',action='store_true')
    parser.add_argument('--echelon',action='store_true')
    args = parser.parse_args()
    assert __debug__
    if args.complete:
        gpu=GPU(args.last>192, args.echelon)
        try:
            rows=table('gpu.jsonl',129,min(args.last,192))
            if args.last>192:
                rows.update(table('wide.jsonl',193,args.last))
            complete(gpu, rows,args.exact)
        finally:
            gpu.close()
    audit(args)
