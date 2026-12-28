"""Exact numerical margins for the induction in effective.md.
This program uses rational lower and upper bounds on square roots throughout.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json


def cheap(n,h):
    return sum((j+h-1)//h for j in range(1,n+1))


def cap(h):
    return max(j for j in range(h//2+1)
               if not j or j*j//2+(1 if j in (4,7) else 2) <= h)


def main():
    m = 1000
    c = 750
    rate = F('1.175')
    g = F('1.3')
    # Angle in the Fourier lifting.
    angle = F('.27')
    assert angle-angle**3/6 > F('.26')
    assert F('3.14')*(1-angle**2/6) > F('3.1')

    # Initial deletion chain. The power inequalities propagate by
    # induction from the displayed starting indices.
    assert (50*21)**2 <= 2**21
    assert F(22,21)**2 < 2
    assert 105*17*2**16 <= 4*3**16 and 2*18 <= 3*17
    assert F('.84')*F(125,2) == F(105,2)
    assert 2*F('.95')-F('.02') == F('1.88')
    assert F('1.88')-2*F('.1') == F('1.68')
    assert 1-F('.01')/F('.75') > F('.95')
    assert 1-F('.11')/F('.75') > F('.70')
    for level, j, slope in [(336,3,126),(714,7,147)]:
        assert 2*level*m > 100*(2*j*m+1)
        assert 168*j == slope*(j+1)
    assert 2*336 == 168+84*6 == 126*6-84
    assert 2*714 == 126*12-84 == 147*12-336
    assert 147*F('.034')-F(336,m)-F(400,m*m) >= 200*F('.023')

    # End of the search for a step with small boundary.
    high = F('.5005')
    assert (F('.75')-F(1,m))**2 > high
    assert (1-F(1,m))**2/2 > F('.49')
    assert (F('.75')-F(1,m))**2/2 > F('.023')
    assert (F('.023')+rate/2*((F('.95')**2-F('.75')**2)-F('1.70')/m)
            +(F('.75')-F(1,m))**2/2 > high)
    assert F('.75')**2-F(14,m)-F(1024,m**2) > high

    cert = json.loads(Path(__file__).with_name('certificate.json').read_text())
    row, = [v for v in cert['spectra'] if v[:4] == [1300,950,700,1175]]
    for a,(eps,_) in zip((0,100,200,300,400,450),row[-1],strict=True):
        assert max(F('.023'),F('.49')*a/1000)*m*F(eps,100000) >= rate*F('.95')

    # Large c and positive height bound L. Split the levels for L >= 11.
    assert (F('.094')**2)*c > 5*g
    assert F('.906')**2*c > 2*g
    assert F('1.54')**2 > 20*g/11 and F('3.23')**2 > 8*g
    assert (2-g-4*g/11-F(7,c))**2*c > F('4.77')**2
    # 3 <= L <= 10. Density lower bound and switch and triple costs.
    assert (c-730)**2 > 5*73
    assert (F(1)/g-F('.72'))**2 > F(5,3*c)/g
    assert F('.02')*F('.906')*c > 8
    assert (F('.7')-F('.5'))*74 > 3
    for L in range(3,11):
        r = (L-1).bit_length()
        assert F('.7')**2*L/2+F('.7')/2 >= 1+F(2*r+2,74)
        assert 2*((r+2)*L+1)-1 <= F('.17')*c
        for v in range(1,L//2+1):
            q,t = divmod(L,2*v)
            assert 3*(q*v+min(v,t)) <= 2*L
    # L = 1,2. At most 2 ceil(log2(2c)) same-height pairs.
    assert 2**10 < 2*c <= 2**11 and 22 <= F('.03')*c
    assert 24 <= F('.03')*1024
    assert F('.906')-F('.06')-F(2,c) > g/2
    assert F('.12')+F(5,c) < F('.17')

    # Large kernels, then the remaining nonsaturated cases.
    for h,sq in ((F(64),F('.28')),(g*c,F('.072'))):
        assert sq*sq*h > 5
        assert F(1,2)-sq-h/(8*c)-1/(2*h)-1/(c*h) > F('.20')
    assert 4*g/64 < F('.17')
    assert (c-630)**2 > 5*63
    assert 8*g < 14 and F(63**2,4) < 1024
    for h in range(30,64):
        assert (F(h-1,2)-cap(h)-4*g)*c > F(h*h,8)+1

    # Refinement for h <= 29. Let u=floor(m/(3h)).
    for h in range(1,30):
        assert 10*(F(2,3)*c-F(h,2)) > 4*g*c+F(h*h,8)+1
        j = 2*((10//h)+1)+1
        s = 2*j-2+9//h
        u = c//(3*h)
        assert s < u
        w = 2*s+3-2*j
        assert w >= s+1+9//h and (j//2)*h >= 11
        assert 2*h*h*s*(s+1) <= (c-h//2)**2
        upper = (1+4*g)*3*(u+1)+1+F(h,8)+F(1,h)
        assert w+cheap(h*u-9,h)-cheap(h*s,h) > upper
        assert cheap(h*(u+1)-9,h)-cheap(h*u-9,h) >= (1+4*g)*3
        assert (2*j-1)*h+F(h*h,8)+1 < c//2
        assert c//2 < F(2,3)*c-h//2
        if cap(h) == h//2:
            assert h in (1,2,3,4,5,6,7,9)
            assert h*u*(u+1)//2-5 > upper
            assert h*(u+1) >= (1+4*g)*3
    print('Exact margins for the infinite induction passed')


if __name__ == '__main__':
    main()
