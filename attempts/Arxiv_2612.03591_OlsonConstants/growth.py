"""Inclusive support lower bounds. All arithmetic in this calculation is integral.
See effective.md for the word length inequality and replay.py for the verification
of the input about groups of order at most SMALL.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256

SMALL = 128


def small_profile(j):
    if j == 0:
        return 1
    return j*j//2 + (1 if j in (4, 7) else 2)


def involutions(m, budget):
    """Maximum possible number in a free m-set of support at most budget."""
    i = min(m, budget.bit_length()-1)
    while i and 2**i * (m-i+1) > budget:
        i -= 1
    assert 2**i * (m-i+1) <= budget
    return i


def capacity(h, lower):
    if not h:
        return 0
    a = min(h//2, bisect_right(lower, h)-1)
    if h <= SMALL:
        while small_profile(a) > h:
            a -= 1
    return a


def sizes(c, i, a):
    """Lower intercept x and slope v for the sumsets of the signed directions."""
    x = 2*c+1-min(c, i)
    v = max((2*x+2)//3, x-1-2*a)
    assert 2 <= v < x and 3*v >= 2*x
    return x, v


def step(b, x, v):
    """Loss guaranteed for every smaller-side size at least b."""
    assert b >= 2
    j = max(0, (2*b-x+v-1)//v)
    C = 1+j*x+v*j*(j-1)//2
    if (j+1)*b < C:
        d = (C-1)//(j+1)**2+1
    else:
        d = (b*b-1)//(2*(j+1)*b-C)+1
    d = min(d, (C+x+j*v-1)//(j+2)**2+1)
    if 2*b <= x:
        d = max(d, min((x+4)//4, b-b*(b-1)//(x-1)))
    return d


def build(limit):
    y = [1, 2, 4]
    caps = [0, 0]
    for m in range(3, limit+1):
        caps.append(capacity(m-1, y))
        z = m*(m+1)//2+1
        i = involutions(m, z-1)
        u = 0
        for c in range(m, 1, -1):
            z = min(z, u+2*y[c-1])
            x, v = sizes(c, i, caps[c-1])
            b = min(u+2, y[c]-2) if c < m else 2
            u += step(b, x, v)
        y.append(max(y[-1]+1, min(z, u+2)))
    return y


LOWER = build(1000)


@lru_cache(None)
def cap(h):
    assert 0 <= h < LOWER[-1]
    return capacity(h, LOWER)


def kernel(h, a):
    assert 0 <= a <= cap(h)
    return max(LOWER[a], small_profile(a)) if h <= SMALL else LOWER[a]


def digest():
    return sha256(','.join(map(str, LOWER)).encode()).hexdigest()


if __name__ == '__main__':
    for j, value in enumerate(LOWER):
        assert 5*(value-1) >= j*j
        if j >= 96:
            assert 4*value > j*(j+1)
        assert j == 0 or cap(j) >= cap(j-1)
    print("1001 support bounds verified", digest())
