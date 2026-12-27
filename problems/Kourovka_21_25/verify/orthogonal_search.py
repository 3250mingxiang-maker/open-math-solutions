"""Odd-order generator certificates for the two binary orthogonal families.
See large_search.md. Sign is encoded by the Arf invariant 0 (plus) or 1 (minus).
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from random import Random
from time import perf_counter

from audit import factor
from binary import (block, eliminate, flip, ident, inverse_sp, mm, quad,
                    random_sp, symplectic)
from large_search import test

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def targets(lo,hi):
    primes = {}
    for k in range(1,hi+1):
        if k>=lo:
            for sign in (0,1):
                allowed = dict(primes)
                for r in factor((1<<k)-(-1)**sign):
                    allowed.setdefault(r,k)
                for (r,i),(s,j) in combinations_with_replacement(sorted(allowed.items()),2):
                    yield (k,sign,r,i,s,j)
        for direction in (1,-1):
            for r in factor((1<<k)+direction):
                primes.setdefault(r,k)


def qform(ell,x):
    return quad(x) ^ ((ell&x).bit_count()&1)


def pullback(A,ell):
    return sum(qform(ell,x)<<i for i,x in enumerate(A))


@lru_cache(None)
def invariant_block(k,r):
    C = block(k,r)
    rows = eliminate((((x^(1<<i))<<1) | quad(x)) for i,x in enumerate(C))
    assert set(rows)==set(range(1,2*k+1))
    v = 1
    for i in range(1,2*k+1):
        if (rows[i]&v).bit_count()&1:
            v |= 1<<i
    ell = v>>1
    assert pullback(C,ell)==ell
    return ell


@lru_cache(None)
def form_block(m,sign,r,k):
    C = block(k,r)
    t = m//k if k!=1 else (2*m+1)//3
    part = invariant_block(k,r)
    if t*k==m and t*quad(part)%2 != sign:
        t -= 1
    assert t > 0
    A = tuple(x<<(2*k*j) for j in range(t) for x in C)+ident(2*m)[2*k*t:]
    ell = sum(part<<(2*k*j) for j in range(t))
    if quad(ell)!=sign:
        assert t*k<m
        ell ^= 3<<(2*t*k)
    assert quad(ell)==sign and pullback(A,ell)==ell and symplectic(A)
    return A,ell


def matrices(case,seed):
    m,sign,r,k,s,h = case
    A,a = form_block(m,sign,r,k)
    D,d = form_block(m,sign,s,h)
    R = random_sp(2*m,seed)
    v = flip(pullback(R,a)^d)
    assert qform(d,v)==0
    # P = R T_v transports the form of D to the form of A.
    rv = 0
    for i in range(2*m):
        if (v>>i)&1:
            rv ^= R[i]
    P = tuple(x^rv if (v>>(i^1))&1 else x for i,x in enumerate(R))
    assert symplectic(P) and pullback(P,a)==d
    B = mm(P,mm(D,inverse_sp(P)))
    assert pullback(B,a)==a and quad(a)==sign
    return A,B,r,s


def find(case):
    rng = Random(str(case))
    for trial in range(1,1001):
        seed = rng.getrandbits(63)
        result = test(*matrices(case,seed),orthogonal=True)
        if result:
            return [*case,seed,*result,trial]
    raise AssertionError(('inconclusive',case))


def verify(item):
    case,row = item
    assert row[:6] == list(case)
    seed,stop,i,P,trial = row[6:]
    assert 1<=i<=stop<=8 and trial>0
    assert test(*matrices(case,seed),stop=stop,orthogonal=True)==[stop,i,P]
    return row


def main():
    ac = argparse.ArgumentParser()
    ac.add_argument('action',choices=['search','verify'])
    ac.add_argument('path')
    ac.add_argument('--lo',type=int,default=8)
    ac.add_argument('--hi',type=int,default=32)
    ac.add_argument('--jobs',type=int,choices=(1,2),default=2)
    args = ac.parse_args()
    assert 8<=args.lo<=args.hi<=40
    start = perf_counter()
    tasks = list(targets(args.lo,args.hi))
    rows = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        if args.action == 'search':
            with open(args.path,'w',encoding='utf8') as out:
                for row in pool.map(find,tasks,chunksize=8):
                    if not rows or rows[-1][0] != row[0]:
                        print('Starting rank',row[0],'completed',len(rows),
                              'seconds',round(perf_counter()-start,2),flush=True)
                    rows.append(row)
                    print(json.dumps(row,separators=(',',':')),file=out,flush=True)
        else:
            with open(args.path,encoding='utf8') as src:
                data = [json.loads(line) for line in src]
            assert len(tasks)==len(data)
            rows = list(pool.map(verify,zip(tasks,data),chunksize=8))
    print('Ranks',args.lo,'through',args.hi,'certificates',len(rows),
          'plus',sum(t[1]==0 for t in rows),'minus',sum(t[1]==1 for t in rows),
          'equal primes',sum(t[2]==t[4] for t in rows),
          'maximum trials',max(t[-1] for t in rows),'seconds',round(perf_counter()-start,2))


if __name__ == '__main__':
    main()
