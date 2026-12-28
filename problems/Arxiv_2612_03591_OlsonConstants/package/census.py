"""Replay signed-support exclusions with a CPU. See solution.md for the proof.
The profiles below are tested, not assumed. The output uses the little-endian
invariant-factor numbering of the earlier data for lower witnesses.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
import math
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def smith(n, base=1):
    if n == 1:
        yield ()
    for i in range(max(base, 2), n + 1, base):
        if n % i == 0:
            for rest in smith(n // i, i):
                yield (i, *rest)


def bound(n):
    # A cyclic free set of size cutoff - 1, for the precise rounding.
    if n in (1, 3, 5):
        return {1: [], 3: [1], 5: [1, 2]}[n]
    k = math.isqrt(2*n - 1)
    if n % 2 == 0:
        return sorted((i+1)//2 + (n//2 if i % 2 == 0 else 0) for i in range(k))
    if k*(k+1)//2 < n:
        return list(range(1, k+1))
    if k*(k+1)//2 <= n+1:
        return [1, *range(3, k+1), n-2]
    for s in range(1, k):
        if 25*s*(s+1) == 2*n:
            return sorted([n//5, 2*(n//5)] + [i+j*(n//5) for i in range(1,s+1) for j in range(5)])
    return list(range(1, k))


def verify_cyclic(n, witness):
    reach = 1
    full = (1 << n) - 1
    assert len(set(witness)) == len(witness)
    for a in witness:
        assert 0 < a < n
        new = (reach << a & full) | reach >> (n-a)
        assert not new & 1
        reach |= new
    assert len(witness)**2 < 2*n


def p_capacity(g):
    if not g:
        return 0
    b = g[-1]
    p = next((d for d in range(2, math.isqrt(b)+1) if b % d == 0), b)
    while b % p == 0:
        b //= p
    if b == 1:
        return sum(x-1 for x in g)
    return None


def simple(g, goal):
    n = math.prod(g)
    if n <= 5:
        if n == 4 and len(g) > 1:
            assert g == (2,2) and goal == 3
            assert all(sum(v) % 2 == 0 for v in zip((1,0), (0,1), (1,1)))
        else:
            assert len(g) <= 1
            assert goal > n//2
        return 'small'
    cap = p_capacity(g)
    if cap is not None and cap < goal:
        return 'p-group'
    return None


def profile(n, k):
    return [0]+[i*i//2 + int(i not in (4,7)) for i in range(1,k)]+[n]


def recover(g, reps):
    # search.cpp uses the largest cyclic factor as the least significant digit.
    def unpack(x):
        a = []
        for d in reversed(g):
            x, v = divmod(x, d)
            a.append(v)
        assert x == 0
        return tuple(reversed(a))

    def pack(x):
        return sum(y*math.prod(g[:j]) for j,y in enumerate(x))

    def add(x, y):
        return tuple((a+b) % d for a,b,d in zip(x,y,g))

    def neg(x):
        return tuple(-a % d for a,d in zip(x,g))

    items = [unpack(x) for x in reps]
    zero = tuple(0 for _ in g)
    assert zero not in items and len(set(items)) == len(items)
    assert all(neg(x) != y for i,x in enumerate(items) for y in items[:i])
    support = {zero: (1, 0)}
    for i, x in enumerate(items):
        new = support.copy()
        for y, (c, mask) in support.items():
            t = add(x, y)
            new[t] = (new.get(t, (0,0))[0] + c, mask | 1 << i)
        support = new
    choice = next(mask for c,mask in support.values() if c == 1)
    free = [neg(x) if choice & (1 << i) else x for i,x in enumerate(items)]
    sums = {zero}
    for x in free:
        extension = {add(x, y) for y in sums}
        assert zero not in extension
        sums |= extension
    assert len(set(free)) == len(free) and len(sums) == len(support)
    return sorted(map(pack, free)), len(sums)


def run(g, f, engine, policy=1, seed=7):
    args = [str(engine.resolve()), ','.join(map(str,f[1:])), str(policy), str(seed), *map(str,g)]
    proc = subprocess.run(args, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError((args, proc.returncode, proc.stderr))
    data = json.loads(proc.stdout)
    n = math.prod(g)
    assert data['order'] == n and data['factors'] == list(g)
    assert data['ok'] is True or data['ok'] is False
    assert len(data['steps']) == len(data['calls']) == len(f)
    trials = sum(data['steps'])
    if not data['ok']:
        witness, size = recover(g, data['representatives'])
        assert size == data['support'] and size <= f[len(witness)]
        return trials, witness
    assert not data['representatives'] and not data['support']
    return trials, None


def check(g, engine, policy, seed):
    n = math.prod(g)
    if policy == -1:
        policy = 1 if n <= 256 else 4 if n <= 309 else 5
    cyc = bound(n)
    verify_cyclic(n, cyc)
    goal = len(cyc)+1
    if len(g)>1 and n in (25,75,375):
        goal -= 1
    row = dict(n=n, g=list(g), k=goal, method=simple(g, goal) or 'search')
    if len(g)<=1:
        row['lower'] = cyc
    if row['method'] == 'search':
        tries, foil = run(g, profile(n, goal), engine, policy, seed)
        if foil is not None:
            raise ValueError(('inspect profile violation',g,goal,foil))
        row.update(trials=tries)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--last',type=int,default=192)
    parser.add_argument('--engine',type=Path,default=HERE/'.local/search')
    parser.add_argument('--policy',type=int,default=-1,choices=range(-1,7))
    parser.add_argument('--seed',type=int,default=7)
    parser.add_argument('--workers',type=int,default=1,
                        help='concurrent group decisions, one CPU thread each')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--only',type=int,nargs='+')
    args = parser.parse_args()
    assert 1 <= args.first <= args.last <= 512
    work = [tuple(args.only)] if args.only else [
        g for n in range(args.first,args.last+1) for g in smith(n)]
    assert args.workers > 0 and len(set(work)) == len(work)
    def decide(g):
        return check(g,args.engine,args.policy,args.seed)
    def dispatch():
        if args.workers == 1:
            yield from map(decide,work)
            return
        # Most time is spent in the last few orders. Start them early,
        # then restore table order before serializing. No old decisions
        # are accepted as input.
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(decide,g):g for g in reversed(work)}
            complete = {}
            for job in as_completed(futures):
                g = futures[job]
                complete[g] = job.result()
                if len(complete)%10==0 or math.prod(g)>240:
                    print('Finished',len(complete),'of',len(work),g,flush=True)
            for g in work:
                yield complete[g]
    done = set()
    attempts = 0
    with args.output.open('x') as out:
        for g,row in zip(work,dispatch(),strict=True):
            assert g not in done and tuple(row['g']) == g
            print(json.dumps(row,separators=(',',':')),file=out,flush=True)
            done.add(g)
            attempts += row.get('trials',0)
            if row['n']>=115 or len(done)%20==0:
                print(g,row['k'],row.get('trials',row['method']),flush=True)
    assert len(done)==len(work)
    print(len(done),'groups,',attempts,'extension trials')


if __name__ == '__main__':
    main()
