"""Exact endpoint inequalities for E6, twisted E6, E7 and E8. See E_types.md."""
from fractions import Fraction as F
from math import prod
import sympy as sp
from e_roots import evaluate,DEG,X,system
from small_profiles import factor,part


def normalizers(data):
    bounds={(6,False):(27,6),(6,True):(3,8),(7,False):(18,13),
            (7,True):(18,13),(8,True):(200,14),(8,False):(200,14)}
    out={}
    extra=set()
    for (n,d),(a,rest,h,l,c) in data.items():
        emax,power=bounds[n,bool(h)]
        phi=sp.Poly(sp.cyclotomic_poly(d,X),X)
        corr=sum(F(abs(int(v)),2**i) for i,v in enumerate(phi.all_coeffs()))
        # The only primes with a Weyl contribution divide a degree.
        divs=prod(z//d for z in DEG[n] if z%d==0)
        possible={r for r in factor(divs) if r%2 and not (r-1)%d}
        extra.update((n,d,r) for r in possible)
        # Minimum odd prime congruent to 1 mod d outside the exceptional set.
        v=next(i for i in range(3,256,2) if (i-1)%d==0 and i not in possible and factor(i)=={i:1})
        assert power>=n+h
        for r in sorted(possible|{v}):
            b=F(c,r**a*part(divs,r))*corr**a*F(3,2)**(n-l-a*phi.degree())
            if l==2: b*=2   # A2
            if (n,d)==(6,2):
                assert rest==(X-1)**2 or sp.expand(rest-(X-1)**2)==0
                # (x+1)^4(x-1)^2 = (x+1)^2(x^2-1)^2
                b=F(c,r**a*part(divs,r))*F(3,2)**2
            b/=2**(power-n-h)
            assert b<=emax,(n,d,r,b,emax)
            key=n,power
            out[key]=max(out.get(key,(F(0),0,0)),(b,d,r))
    assert extra=={(6,1,3),(6,1,5),(6,2,3),
                   *((n,d,r) for n in (7,8) for d in (1,2) for r in (3,5,7)),(8,4,5)}
    assert {k:len([z for z in data if z[0]==k]) for k in DEG}=={6:9,7:13,8:17}
    for key in sorted(out):
        print('Rank, exponent',key,'largest coefficient and (d,r)',*out[key])


def parabolic_rows(n, twisted=False):
    """Derive indices and flag dimensions by an independent root and weight calculation."""
    C,_,R=system(n)
    orbits=([(0,4),(1,3),(2,),(5,)] if twisted else [(i,) for i in range(n)])
    rows=[]
    for deleted in orbits:
        dim=sum(all(x>=0 for x in b) and any(b[i]>0 for i in deleted) for b in R)
        # In fundamental-weight coordinates, s_i subtracts the i-th pairing times alpha_i.
        v=tuple(int(i in deleted) for i in range(n))
        cols=[[int(a) for a in c] for c in C]
        todo=[v]
        seen={v}
        for x in todo:
            for i,y in enumerate(x):
                if y:
                    u=tuple(a-y*b for a,b in zip(x,cols[i]))
                    if u not in seen:
                        todo.append(u)
                        seen.add(u)
        rows.append((len(seen),int(dim)))
    print('Parabolic pairs',n,'twisted' if twisted else 'split',sorted(rows))
    return sorted(rows)


def endpoints():
    q=2
    for n,z in ((6,3),(7,2)):
        assert prod(1-F(1,q**d) for d in DEG[n])/z > {6:F(1,5),7:F(1,3)}[n]
    assert prod(1-F(1,q**i) for i in range(2,9))>F(1,2)
    assert (1-F(1,q**8))*prod(1-F(1,q**(2*i)) for i in range(1,8))>F(1,2)
    def flags(rows):
        return sum(F(u**2,q**dim) for u,dim in rows)
    r6,t6,r7=parabolic_rows(6),parabolic_rows(6,True),parabolic_rows(7)
    assert r6==[(27,16)]*2+[(72,21)]+[(216,25)]*2+[(720,29)]
    assert t6==[(72,21),(270,24),(720,29),(2160,31)]
    assert r7==[(56,27),(126,33),(576,42),(756,42),(2016,47),(4032,50),(10080,53)]
    a,t=flags(r6),flags(t6)
    m=3*q**52+8*q**46+(2000+20*q)*q**39
    for scale,y in [(1,27*q**6),(q+1,3*q**8)]:
        cost=max(a,t)*scale**2+F(5*m*y**2,q**78)
        print('E6 either sign, flag multiplier',scale,'bound',cost)
        assert cost<F(4,5)
    a=flags(r7)
    z=F(3*16*(500+2*q),q**54)+F(2*10**6,q**63)
    cost=a*(q+1)**6+z*(18*q**13)**2
    print('E7 bound',cost)
    assert cost<F(1,10)
    z=F(50+q,q**57)+F(360*8*61*q**2,7*q**64)
    cost=z*(200*q**14)**2
    print('E8 bound',cost)
    assert cost<F(1,10)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    normalizers(evaluate())
    endpoints()
