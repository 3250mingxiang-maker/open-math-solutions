"""Fill the two legacy gaps and recheck all maxima up to order 192.
Use after replaying census.py and binary.py. Legacy data supply lower witnesses only.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
from math import prod
from pathlib import Path
from census import HERE, profile, run, simple, smith


def monitor(g,labels):
    # Lower witness check by ordinary mixed-radix arithmetic.
    n = prod(g)
    assert all(type(x) is int and 0 < x < n for x in labels)
    assert len(set(labels)) == len(labels)
    def add(a,b):
        out,step = 0,1
        for d in g:
            out += ((a+b)%d)*step
            a //= d
            b //= d
            step *= d
        return out
    sums = {0}
    for x in labels:
        t = {add(x,y) for y in sums}
        assert 0 not in t
        sums |= t


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--data',type=Path,default=HERE/'orders.jsonl')
    ap.add_argument('--binary',type=Path,default=HERE/'binary.jsonl')
    ap.add_argument('--engine',type=Path,default=HERE/'.local/search')
    ap.add_argument('--output',type=Path,required=True)
    args = ap.parse_args()
    expected = [g for n in range(1,193) for g in smith(n)]
    records = [r for r in map(json.loads,args.data.read_text().splitlines()) if r['n']<=192]
    assert [tuple(r['g']) for r in records]==expected
    legacy = {tuple(r['factors']):r['witness'] for name in ('census','noncyclic')
              for r in map(json.loads,(HERE/(name+'.jsonl')).read_text().splitlines())}
    specialized = {tuple(r['g']):r for r in map(json.loads,args.binary.read_text().splitlines())}
    assert len(specialized)==18
    total = extras = 0
    with args.output.open('x') as dest:
        for g,row in zip(expected,records,strict=True):
            n = prod(g)
            if g in specialized:
                w = specialized[g]['witness']
                assert len(w)==specialized[g]['maximum']
            elif len(g)<=1:
                w = row['lower']
            else:
                w = legacy[g]
            monitor(g,w)
            size = len(w)
            assert size < row['k'] and size*size < 2*n
            if g in legacy:
                assert size==len(legacy[g])
            out = dict(n=n,g=list(g),maximum=size,witness=w)
            if size+1 == row['k']:
                method = 'orders'
            elif g in specialized:
                method = 'binary'
            elif simple(g,size+1):
                method = simple(g,size+1)
            else:
                method = 'refine'
                print('Checking',g,'at',size+1,flush=True)
                tries,violation = run(g,profile(n,size+1),args.engine)
                if violation is not None:
                    raise ValueError(('inspect profile or witness',g,violation))
                out['trials'] = tries
                total += tries
                extras += 1
            out['method'] = method
            print(json.dumps(out,separators=(',',':')),file=dest,flush=True)
    print(len(expected),'exact maxima,',extras,'extra profile searches,',total,'extra trials')


if __name__=='__main__':
    main()
