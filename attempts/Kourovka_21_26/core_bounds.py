"""Exact checks for the first failing layers and solvable order bounds.

The cut-off on exponents is only for displaying examples and is not used
to truncate the argument for general Mersenne primes.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
import json


def prime(n):
    d=2
    while d*d<=n:
        if n%d==0:
            return False
        d+=1
    return n>=2


def first(e):
    p=2**e-1
    assert prime(p) and prime(e)
    assert all(pow(2,j,p)!=1 for j in range(1,e)) and pow(2,e,p)==1
    assert (p+1)**p > p**(p-2)
    return [p,e,p*e,2**(p*e)*p**(p+1) if p<=127 else None]


def wreath(p):
    # Fix the first nonzero full-support exponent to 0. The coefficients
    # of the cycle carrying the vector to itself determine the subgroup.
    assert p in (3,7)
    fixed=set()
    for values in product(range(p),repeat=p-1):
        v=(0,*values)
        a=tuple((v[i]-v[i-1])%p for i in range(p))
        assert sum(a)%p==0 and a not in fixed
        fixed.add(a)
    assert len(fixed)==p**(p-1)
    # At partial support every set of unused coordinates gives a distinct
    # diagonal stabilizer. Only the singletons give minimal stabilizers.
    hist=Counter()
    for empty in range(1<<p):
        zero=empty.bit_count()
        size=p**zero if 0<zero<p else p**(zero+1)
        hist[size]+=p**(p-zero)
    assert sum(hist.values())==(p+1)**p
    assert hist[p]==2*p**p and min(hist)==p
    for j in range(2,p):
        assert hist[p**j]==comb(p,j)*p**(p-j)
    return dict(prime=p,stabilizer_histogram=sorted(hist.items()),
                cycle_minima=len(fixed),diagonal_minima=p,
                intersections=len(fixed)+(1<<p)-1)


def binary():
    # Check the six-dimensional symplectic automorphisms on a chosen
    # decomposition into three binary planes, without matrices over F5.
    def fix(x,flip,swap):
        a,b,c=[(x>>(2*i))&3 for i in range(3)]
        if flip:
            a,b,c=([0,2,1,3][y] for y in (a,b,c))
        if swap:
            a,b=b,a
        return a+4*b+16*c==x
    counts=[sum(fix(x,i,j) for x in range(64)) for i,j in product(range(2),repeat=2)]
    assert counts==[64,16,8,8]
    invol=2*(counts[0]-1)+2*(counts[2]+counts[3])
    assert invol==158
    loss=lambda q: (F(invol,q**4)+counts[1]*(F(1,q**2)+F(1,q**6))
                    +F(3,q**3)+F(1,q**7))
    spare=1-loss(5)-F(256,25**3)-F(3*256,5**6)
    assert spare>0
    assert 7**8-7>(2*512+4)*(7+1)
    for a in range(1,6):
        m=prod((2**i-1) for i in range(1,a+1))
        assert all(m%p**3 for p in range(3,32,2) if prime(p))
    return dict(centralizers=counts,linear_loss_at_5=str(loss(5)),
                min_good_at_5=5**8*(1-loss(5)),slack=str(spare))


def main():
    m=[first(j) for j in range(2,20) if prime(2**j-1)]
    assert [row[0] for row in m]==[3,7,31,127,8191,131071,524287]
    z=[wreath(p) for p in (3,7)]
    b=binary()
    assert b["min_good_at_5"].denominator==1
    b["min_good_at_5"]=b["min_good_at_5"].numerator
    assert b["min_good_at_5"]==32095
    bounds=[[d,5**d*m[0][3],3**d*m[1][3]] for d in (16,18,20,24,32,36)]
    assert all(a<b for _,a,b in bounds)
    out=dict(mersenne=m,sharp=z,block8=b,orders=bounds)
    Path("core_bounds.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("Mersenne cases",m[:2],"sharp spectra",z)
    print("Eight-space normalizer",b,"orders",bounds)


if __name__=="__main__":
    main()
