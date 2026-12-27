"""CFSG order formulas. Enumerate nonabelian simple group orders dividing a given N.

The third coordinate is an upper multiple of the outer automorphism group order.
Names follow the GAP character table identifiers used in tables.json.
"""
from math import gcd, prod
from explore import fac, order

SPORADIC = ('M11 M12 M22 M23 M24 J1 J2 J3 J4 HS McL Suz Co1 Co2 Co3 '
            'He Ru ON HN Ly Th Fi22 Fi23 F3+ B M').split()


def lie_orders(p, f, bound):
    """bound is floor(v_p(N)/f). Exclude duplicate names for isomorphic groups."""
    q=p**f
    d=2
    while d*(d-1)//2 <= bound:
        pp=q**(d*(d-1)//2)
        if not ((d==2 and q in [2,3,4,5,7,9]) or (d==4 and q==2)):
            z=gcd(d,q-1)
            yield f'L{d}({q})',pp*prod(q**i-1 for i in range(2,d+1))//z,z*f*(1 if d==2 else 2)
        if d>=3 and (d,q)!=(3,2):
            z=gcd(d,q+1)
            yield f'U{d}({q})',pp*prod(q**i-(-1)**i for i in range(2,d+1))//z,z*2*f
        d+=1
    d=2
    while d*d<=bound:
        z=gcd(2,q-1)
        size=q**(d*d)*prod(q**(2*i)-1 for i in range(1,d+1))//z
        if d>2 or q>3:   # S4(3) = U4(2)
            yield f'S{2*d}({q})',size,z*f*(2 if p==2 and d==2 else 1)
        if d>=3 and p!=2:
            yield f'O{2*d+1}({q})',size,z*f
        d+=1
    d=4
    while d*(d-1)<=bound:
        for sign in [1,-1]:
            w=q**d-sign
            z=gcd(4,w)
            size=q**(d*(d-1))*w*prod(q**(2*i)-1 for i in range(1,d))//z
            yield 'O%d%s(%d)'%(2*d,'+' if sign==1 else '-',q),size,z*f*(6 if d==4 and sign==1 else 2)
        d+=1
    if p==2 and f>=3 and f%2:
        if bound>=2: yield f'Sz({q})',q**2*(q*q+1)*(q-1),f
        if bound>=12: yield f'2F4({q})',q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1),f
    if p==3 and f>=3 and f%2 and bound>=3:
        yield f'R({q})',q**3*(q**3+1)*(q-1),f
    if q>=3 and bound>=6:
        yield f'G2({q})',q**6*(q**6-1)*(q*q-1),f*(2 if p==3 else 1)
    if bound>=12:
        yield f'3D4({q})',q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1),3*f
    if bound>=24:
        yield f'F4({q})',q**24*prod(q**i-1 for i in (2,6,8,12)),f*(2 if p==2 else 1)
    if bound>=36:
        for sign in [1,-1]:
            z=gcd(3,q-sign)
            yield ('E6' if sign==1 else '2E6')+f'({q})',q**36*prod(q**i-sign**i for i in (2,5,6,8,9,12))//z,2*z*f
    if bound>=63:
        z=gcd(2,q-1)
        yield f'E7({q})',q**63*prod(q**i-1 for i in (2,6,8,10,12,14,18))//z,z*f
    if bound>=120:
        yield f'E8({q})',q**120*prod(q**i-1 for i in (2,8,12,14,18,20,24,30)),f


def simple_divisors(n, db, factors=None, alternating=True):
    if factors is None: factors=fac(n)
    def candidates():
        for g in SPORADIC:
            yield g,order(db[g]),2  # upper multiple, also when Out is trivial
        yield "2F4(2)'",17971200,2
        if alternating:
            a,size=5,60
            while n%size==0:
                yield f'A{a}', size, 4 if a==6 else 2
                a+=1
                size*=a
        for p,v in factors.items():
            for f in range(1,v+1):
                yield from lie_orders(p,f,v//f)
    for g,size,outer in candidates():
        if n%size==0:
            if g in db:
                assert order(db[g])==size,(g,size,order(db[g]))
            yield g,size,outer
