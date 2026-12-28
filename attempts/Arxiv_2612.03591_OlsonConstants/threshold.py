"""Compute a finite proof certificate for the thresholds in effective.md.

The search for rates and cutoffs is deterministic. An unsuccessful choice can
only lower the result. audit_threshold.py verifies the certificate separately.
Run replay.py to check the small-kernel input as well.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
from pathlib import Path
from collections import defaultdict

from growth import LOWER, cap, digest, involutions, sizes, step
from intervals import profile
from spectral import deficit, menu, select

HERE = Path(__file__).resolve().parent
START = 96
SWITCH = 172
END = 1000
# A convenient choice of gamma in units of 1/20 for c=25,...,170.
# These are trial parameters. All the associated bounds are checked.
TOP = [
    25, 26, 26, 25, 26, 26, 27, 27, 26, 27, 27, 28, 28, 28, 28, 28,
    29, 28, 29, 29, 29, 29, 28, 30, 29, 30, 29, 30, 30, 31, 30, 31,
    30, 31, 31, 31, 31, 30, 30, 31, 32, 31, 31, 31, 31, 32, 31, 31,
    30, 30, 32, 31, 31, 30, 31, 31, 31, 31, 30, 30, 30, 31, 31, 31,
    31, 31, 31, 31, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31,
    32, 31, 31, 31, 31, 32, 32, 32, 31, 31, 31, 31, 31, 32, 31, 31,
    32, 31, 31, 31, 31, 32, 31, 32, 32, 31, 32, 32, 32, 32, 32, 31,
    32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
    32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 32, 32, 32, 33, 33, 33,
    33, 33,
]


def parameters(c):
    assert 25 <= c < SWITCH
    high = 50*TOP[c-25]
    if c >= START:
        return [high]
    return [1100 if c <= 45 else 1300, high]


def geometry():
    assert len(TOP) == SWITCH-26
    rows = defaultdict(list)
    for c in range(25, SWITCH-1):
        for gamma in parameters(c):
            d = profile(c,gamma,max(START,c))
            assert d is not None, (c,gamma)
            rows[c].append((gamma,d))
    print('Small interval profiles:',sum(map(len,rows.values())),flush=True)
    for c in range(START+1,750):
        d = profile(c,1300,max(c,SWITCH),True)
        assert d is not None and d <= 14*c+1024, (c,d)
    print('Wide interval profiles:',750-START-1,flush=True)
    return rows


def multiple(t, d):
    return (t+d-1)//d*d


def prove(m, budget, y, i, rows, used=None, generic=False):
    """Attempt a contradiction to the indicated support/order budgets.
    i is exact below SWITCH and an upper bound in the generic phase.
    Failure returns 0. Success returns the final tail size."""
    d = 1 if generic else 2**i
    B = budget//d*d
    u = 0
    barrier = None
    stop = START+1 if generic else i+1
    for c in range(m,stop-1,-1):
        if c < m:
            lower = y[c]
        elif generic:
            lower = LOWER[m]
        else:
            lower = max(LOWER[m], (m-i+1)*d)
        if lower+u > B:
            return c
        if c <= i+1 or 2*y[c-1]+u <= B:
            return 0
        x,v = sizes(c,i,cap(c-1))
        b = min(u+2*d, lower-2*d)
        delta = multiple(step(b,x,v),d)
        if c < m and c >= 25 and b > 5*c:
            for gamma,omega in ([(1300,14*c+1024)] if generic else reversed(rows[c])):
                direct = 2*(B-u) < c*c-omega
                restore = (barrier > omega and (m >= START or m*m-omega > 2*B))
                if not (direct or restore):
                    continue
                choice = select(gamma,b,c,max(LOWER[m],u+lower),x,v)
                if choice is not None:
                    key, witnesses = choice
                    gain = multiple(key[-1]*c//1000+1,d)
                    if gain > delta:
                        delta = gain
                        if used is not None:
                            used[key] = witnesses
                break
        limit = (c-1)**2-B+u
        barrier = limit if barrier is None else min(barrier,limit)
        u += delta
    return 0


def below(m, y, i, rows, used):
    d = 2**i
    trivial = multiple(max(LOWER[m], y[-1]+d),d)
    lo = trivial
    hi = multiple(m*m//2+2,d)+d
    while hi-lo > d:
        t = (hi+lo)//(2*d)*d
        if prove(m,t-1,y,i,rows):
            lo = t
        else:
            hi = t
    if lo > trivial:
        assert prove(m,lo-1,y,i,rows,used)
    return lo


def calculate(rows):
    used = {}
    tables = []
    ends = []
    max_i = max(involutions(m,m*(m+1)//2-2) for m in range(START,SWITCH))
    assert max_i == 6
    for i in range(max_i+1):
        d = 2**i
        y = [0]*i+[d,2*d]
        for m in range(i+2,START):
            y.append(below(m,y,i,rows,used))
        tables.append(y.copy())
        tail = []
        for m in range(START,SWITCH):
            B = m*m//2+1 if i else m*(m+1)//2-2
            trivial = multiple(max(LOWER[m],y[-1]+d),d)
            c = m if trivial > B else prove(m,B,y,i,rows,used)
            assert c, (m,i,B)
            y.append(max(trivial,multiple(m*m//2+2,d)))
            tail.append(c)
        ends.append(tail)
        print('Involutions',i,'last inputs',tables[i][-3:],'stops',min(tail),max(tail),flush=True)

    y = [m*m//2+2 for m in range(END)]
    tail = []
    for m in range(SWITCH,END):
        B = m*(m+1)//2-2
        c = prove(m,B,y,involutions(m,B),rows,used,generic=True)
        assert c > START, (m,c)
        tail.append(c)
    print('Generic stops',min(tail),max(tail),flush=True)
    ends.append(tail)
    # Infinite continuation, m >= END.
    key = (1300,950,700,1175)
    used[key] = dict(menu(*key[:3]))[key[-1]]
    return dict(base=digest(),geometry=rows,
                spectra=[[g,b,a,l,deficit(g,b),row] for (g,b,a,l),row in sorted(used.items())],
                inputs=tables,stops=ends)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',type=Path,help='save to a fresh path in place of comparing')
    args = p.parse_args()
    answer = calculate(geometry())
    if args.write:
        with args.write.open('x') as f:
            print(json.dumps(answer,separators=(',',':')),file=f)
    else:
        old = json.loads((HERE/'certificate.json').read_text())
        assert json.loads(json.dumps(answer)) == old
    print(len(answer['spectra']),'Fourier rows used. Verified set sizes 96 to 999.')


if __name__ == '__main__':
    main()
