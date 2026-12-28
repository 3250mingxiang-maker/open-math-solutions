"""Exact arithmetic for the scalar-normal-subgroup argument (§24).
Estimates are uniform in the actual multiplicity d/e and the group order.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
import json
from math import prod
from pathlib import Path


def parts(n):
    p = 2
    out = {}
    while p*p <= n:
        while n%p == 0:
            out[p] = out.get(p, 1)*p
            n //= p
        p += 1
    if n > 1:
        out[n] = n
    return out


def symplectic_factors(p, a):
    yield p**(a*a)
    for j in range(1, a+1):
        yield p**(2*j)-1


def group_bound(e):
    blocks = parts(e)
    sizes = [e*e]
    for p, b in blocks.items():
        j, k = 1, p
        while k < b:
            j += 1
            k *= p
        assert k == b
        sizes.extend(symplectic_factors(p, j))
    # Factor the small terms individually, avoiding a large integer factorization.
    out = {}
    for x in sizes:
        for p, a in parts(x).items():
            out[p] = out.get(p, 1)*a
    assert prod(out.values()) == prod(sizes)
    return out


def mixed():
    passed = []
    exceptions = []
    for e in range(3, 512):
        if e & (e-1) == 0:
            continue
        q = 1+2*prod(p for p in parts(e) if p>2)
        coarse = 2*sum(group_bound(e).values())
        loss = F(coarse, q**((e+3)//4)) + F(1, q**(e-1))
        if loss < 1:
            passed.append((loss,e,q))
        else:
            exceptions.append(e)
    assert exceptions == [3,5,6,7,9,12,18,24,27]
    # 2 * e^(2 log_2(e)+3) / r^(e/4), using 2^j <= e < 2^(j+1), r >= 7.
    def exponent(j):
        return 1+2*(j+1)**2+3*(j+1)
    assert exponent(9) < 2**8-1 and exponent(10) < 2*exponent(9)
    assert all(group_bound(e)[5] == 5 for e in (9,18,27))
    assert group_bound(27) == {2:1024,3:3**15,5:5,7:7,13:13}
    special = {
        9: F(2*(2+5), 7**3) + F(2*81,7**6) + F(1,7**8),
        18: F(2*(16+3**7+5),7**5) + F(1,7**17),
        24: F(128,7**12) + F(2*27,7**6) + F(1,7**23),
        27: F(2*(2+3**11+5+7+13),7**7) + F(1,7**26)
    }
    assert all(0 < v < 1 for v in special.values())
    loss,e,q = max(passed)
    return dict(coarse_passes=len(passed), exceptions=exceptions,
                largest_passing_bound=[e,q,str(loss)],
                special={str(e):str(b) for e,b in special.items()})


def binary():
    rows = []
    for m,r in [(4,3), (4,5), (5,3), (6,3)]:
        d = 2**m
        D = 8 if m == 4 else 2**(7*m//3-1)
        # Rank k case in the involution calculation.
        extra = []
        for k in range(2,m+1,2):
            a = d//2 - d//(2**(1+k//2))
            extra.append(F(2**k,r**a))
        assert max(extra)==F(4,r**(d//4))
        two = F(2*d*d*D,r**(d//2)) + (D-1)*max(extra)
        powers = group_bound(d)
        assert powers.pop(2) == 2**(m*m+2*m)
        if (m,r)==(4,3):
            assert powers == {3:243,5:25,7:7,17:17}
            odd = F(sum((a-1)//(p-1) for p,a in powers.items() if p>3),
                    3**7)
        else:
            odd = F(2*sum(powers.values()),r**((d+2)//3))
        loss = two+odd+F(1,r**(d-1))
        assert 0<loss<1
        rows.append([m,r,D,str(two),str(odd),str(loss)])
    # Uniform tail, with 3^(128/3)>2^66 since 3^2>2^3 and 3^12>2^19.
    assert 3**12 > 2**19
    m=7
    d=2**m
    two = F(2*d*d*2**(7*m//3-1),3**(d//2))+F(4*2**(7*m//3-1),3**(d//4))
    odd = F(2**(1+m*m+m),3**((d+2)//3))
    loss = two+odd+F(1,3**(d-1))
    assert loss < 1 and 2**(2*m+2)<3**(d//3)
    return dict(small=rows, m7=str(loss))


if __name__ == "__main__":
    data = {"mixed": mixed(), "binary": binary()}
    Path("scalar_bounds.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(data)
