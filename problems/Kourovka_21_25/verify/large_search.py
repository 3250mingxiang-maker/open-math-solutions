"""Search and replay matrix certificates for Sp(2m,2), 7 <= m <= 40.

Certificate inference uses Guralnick--Malle, Products of conjugacy classes
and fixed point spaces, Theorem 2.2, as detailed in large_search.md.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement
from functools import lru_cache
import json
from math import gcd
from random import Random
from time import perf_counter
from binary import (block, charpoly, common_quadratic, ident, inverse_sp,
                    irreducible, irreducible_action, large_factor, mm,
                    profile, random_sp, symplectic)
from audit import factor

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def targets(lo,hi):
    primes = {}
    for k in range(1,hi+1):
        for sign in (1,-1):
            for r in factor((1<<k)+sign):
                primes.setdefault(r,k)
        if k<lo:
            continue
        available = sorted(primes.items())
        for (r,i),(s,j) in combinations_with_replacement(available,2):
            yield (k,r,i,s,j)


@lru_cache(None)
def repeat_block(m,r,k):
    t = m//k if k != 1 else (2*m+1)//3
    C = block(k,r)
    A = tuple(x<<(2*k*j) for j in range(t) for x in C)+ident(2*m)[2*k*t:]
    assert len(A)==2*m and symplectic(A) and A != ident(2*m)
    return A


def matrices(case,seed):
    m,r,i,s,j = case
    A = repeat_block(m,r,i)
    B = repeat_block(m,s,j)
    P = random_sp(2*m,seed)
    assert symplectic(P)
    return A,mm(P,mm(B,inverse_sp(P))),r,s


def polynomial_in_power(poly,b):
    while poly:
        bit = poly & -poly
        if (bit.bit_length()-1)%b:
            return False
        poly ^= bit
    return True


def test(A,B,r,s,stop=None,orthogonal=False):
    if not orthogonal and common_quadratic(A,B):
        return None
    f = len(A)
    possible = {b:set() for b in {r,s} if f%b==0}
    large = None
    # All the tested words are A^i B with i in [1,8].
    W = B
    for i in range(1,(stop or 8)+1):
        W = mm(A,W)
        poly = charpoly(W)
        for b in list(possible):
            if not polynomial_in_power(poly,b):
                possible[b].add(i%b)
                if (b != r or (b != s and i%b) or len(possible[b])>=2):
                    del possible[b]
        g,h = profile(poly)
        f = gcd(f,g)
        if large is None and h and large_factor(h):
            assert irreducible(h)
            if not irreducible_action(A,B,W,poly,h):
                return None
            large = [i,h]
        if large and f == 1 and not possible:
            return [i,*large]
    return None


def find(case):
    rng = Random(str(case))
    for trial in range(1,1001):
        seed = rng.getrandbits(63)
        result = test(*matrices(case,seed))
        if result:
            return [*case,seed,*result,trial]
    raise AssertionError(('inconclusive',case))


def verify(item):
    case, row = item
    assert row[:5] == list(case)
    seed, stop, j, h, attempts = row[5:]
    assert 1 <= j <= stop <= 8 and attempts > 0
    assert test(*matrices(case,seed),stop=stop) == [stop,j,h]
    return row


def main():
    ac = argparse.ArgumentParser()
    ac.add_argument('action',choices=['search','verify'])
    ac.add_argument('path')
    ac.add_argument('--lo',type=int,default=7)
    ac.add_argument('--hi',type=int,default=40)
    ac.add_argument('--jobs',type=int,choices=(1,2),default=2)
    args = ac.parse_args()
    assert 7 <= args.lo <= args.hi <= 40
    start = perf_counter()
    tasks = list(targets(args.lo,args.hi))
    rows = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        if args.action == 'search':
            with open(args.path,'w',encoding='utf8') as out:
                for row in pool.map(find,tasks,chunksize=6):
                    if not rows or rows[-1][0] != row[0]:
                        print('Starting rank',row[0], 'completed',len(rows),
                              'seconds',round(perf_counter()-start,2),flush=True)
                    rows.append(row)
                    print(json.dumps(row,separators=(',',':')),file=out,flush=True)
        else:
            with open(args.path,encoding='utf8') as src:
                data = [json.loads(line) for line in src]
            assert len(tasks)==len(data)
            rows = list(pool.map(verify,zip(tasks,data),chunksize=8))
    print('Ranks',args.lo,'through',args.hi,'certificates',len(rows),
          'equal primes',sum(t[1]==t[3] for t in rows),
          'both above half rank',sum(2*min(t[2],t[4])>t[0] for t in rows),
          'both strictly between half and full rank',
          sum(t[0]<2*min(t[2],t[4]) and max(t[2],t[4])<t[0] for t in rows),
          'maximum trials',max(t[-1] for t in rows),
          'seconds',round(perf_counter()-start,2))


if __name__ == '__main__':
    main()
