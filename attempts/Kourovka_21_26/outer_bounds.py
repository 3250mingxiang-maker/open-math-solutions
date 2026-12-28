"""Exact estimates for the outer automorphism and permutation extension theorem.

The list cases are certified by psl2_cells.py and outer_cells.py. All ratios in
the arithmetic part are Fractions. No transcendental evaluations or searches for
floating point optima.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path

from psl2_cells import factors

CUTOFF = 4096
LISTS = {4, 5, 7, 8, 9}


def bounds(q, special):
    (r, _), = factors(q).items()
    f = 1
    while r**f < q:
        f += 1
    assert r**f == q
    d = 1 + q % 2
    n = q*(q*q-1)//d
    u, b = factors(n), factors(f*d)
    eps = 1 if q % 4 == 1 else -1
    lost, sizes = {}, {}
    for p in sorted(u.keys() | b.keys()):
        a = u.get(p,1)
        sizes[p] = a*a*b.get(p,1)
        if p == r:
            loss = F(n,q+1)
        elif p == 2:
            assert a == factors(q-eps)[2]
            loss = F(2*n*(1+a//2)**2,q*(q+eps)) + F(2*n*(a//2)**2,q*(q-eps))
        elif a > 1:
            loss = F(2*(q-1 if (q-1)%p == 0 else q+1),d)
        else:
            loss = F(0)
        if f % p == 0:
            t = r**(f//p)
            assert t**p == q
            centralizer = F(t*(t*t-1),2 if r != 2 and p != 2 else 1)
            lifts = q//t if p == r else a
            loss += lifts*lifts*centralizer
        lost[p] = loss
    if q in (16,25,49):
        row = next(v for v in special['outer'] if v['q'] == q)
        assert row['p'] == 2 and row['inner_sylow'] == u[2] and row['outer_sylow'] == b[2]
        assert row['excluded'] == n - sizes[2]*row['free_orbits']
        lost[2] = F(row['excluded'])
    mode = 'all'
    start = n
    if q == 16:
        # Pick any of three free outer color orbits first.
        assert row['free_orbits'] == 3
        start = sizes.pop(2)
        del lost[2]
        mode = 'three'
    elif q%2 and u[2] == q-eps:
        # Preserve an arbitrary REGULAR inner 2-cell.
        assert q >= 17 and f == 1
        start = u[2]**2
        del lost[2],sizes[2]
        sizes[q] = 4*u[2]
        mode = 'prescribed'
        if q == 17:
            for p in sizes:
                entry = special['seventeen'][str(p)]
                sizes[p] = entry['max_cell']
                lost[p] = F(entry['max_excluded'])
    assert set(sizes) == set(lost)
    assert (2 in sizes) == (mode == 'all')
    assert all(0 <= h < start for h in lost.values())
    return mode, start-sum(lost.values()), sizes


def charge(D):
    y = F(16,5)*max(D.values())
    assert y >= 5
    # Missing primes are at least 3. The limit from §16.3 is below 1.
    total = y+1
    for p, size in D.items():
        t = min(p,7)
        ratio = size/y
        z = t * ratio**(t-1)
        assert ratio <= F(5,16) and z < 1
        total += y/t * (z + z**t/(1-z**t))
    return y, total


def large():
    # q >= 4096. Bound f <= sqrt(q)/4 using the two ranges f <= 16 and f >= 16.
    assert 2**16 >= 16*16**2 and F(17,16)**2 < 2
    q = F(CUTOFF)
    assert q == 64**2 == 16**3
    g = 1+1/q
    base = 5/(q-1) + (g*g/9 + 2*g/(3*q) + 2/q**2)/(1-1/q)
    field = 3*(F(6,64)+F(9,64*16))
    assert 4*F(65,64)**2 < 5 and base < F(1,8) and base+field < F(1,2)
    assert F(20,3)*F(1,2)*g**2 < 4 < F(64,6)
    # q = 2^k +/- 1 prime. The opposite even number has at most k distinct odd primes.
    assert F(7,4)**2*g < 4
    m = (1-1/q)**2 - F(1,2) - 2*g/(4*64)
    assert m > F(12,25)
    assert 10/q < F(1,100)
    rat = F(5,8)
    assert 11*rat**10 < F(1,2)
    c = 1+6*F(1,100)**2+2*rat**10/(1-rat)
    assert c*F(2,5)*g**2 < F(12,25)
    return dict(base=str(base), field=str(field), prescribed_lower=str(m),
                prescribed_charge=str(c*F(2,5)*g**2))


def compute():
    special = json.loads(Path('outer_cells.json').read_text(encoding='utf-8'))
    cases = []
    for q in range(4,CUTOFF):
        if q in LISTS or len(factors(q)) != 1:
            continue
        mode, M, D = bounds(q, special)
        y, cost = charge(D)
        # Use a *downward* rounded relative margin and require strict positivity.
        margin = ((1-cost/M)*10**6).__floor__()
        assert 0 < margin < 10**6, (q, M, D, y, cost)
        cases.append([q,mode,str(M),str(y),margin])
    counts = dict(sorted(Counter(x[1] for x in cases).items()))
    print('finite cases',len(cases),counts)
    print('least margin (millionths)',min(cases,key=lambda x:x[-1]))
    print('prescribed',[x[0] for x in cases if x[1]=='prescribed'])
    assert len(cases) == 596 and [x[0] for x in cases if x[1]=='prescribed'] == [17,31,127,257]
    return dict(cutoff=CUTOFF, lists=sorted(LISTS), large=large(), counts=counts,
                columns=['q','mode','M','y','floor_relative_margin_times_1000000'], rows=cases)


if __name__ == '__main__':
    Path('outer_bounds.json').write_text(json.dumps(compute(),separators=(',',':')).replace(
        '],[','],\n[')+'\n',encoding='utf-8')
