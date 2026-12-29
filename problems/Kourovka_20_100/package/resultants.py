"""Eliminate the last exponent t uniformly, using integer polynomial resultants.

For each bad prime p>k+1, some t in [k,p-2] must be a simultaneous
root modulo p.  A gcd of integer resultants restricts p with no upper cutoff.
"""
from math import prod,gcd
from sympy import Poly, symbols, ZZ, resultant
from sieve import strip, prime_factors_small, vander, perm_vander
from time import perf_counter
import sys,json

T = symbols('T')


def coeffs(k,q):
    # Fix the constant sign, then evaluate Glynn on the other k-1 columns.
    X = [x**q for x in range(1,k)]
    rows = [tuple(2*x**j for x in X) for j in range(1,k)]
    vals = [1+sum(col)//2 for col in zip(*rows)]
    signs = [1]*k
    accum = [prod(vals)]*k
    for i in range(1,1<<(k-1)):
        j = (i & -i).bit_length()
        signs[j] *= -1
        if signs[j] > 0:
            vals = [x+d for x,d in zip(vals,rows[j-1])]
        else:
            vals = [x-d for x,d in zip(vals,rows[j-1])]
        w = -prod(vals) if i&1 else prod(vals)
        accum = [v+w if s>0 else v-w for v,s in zip(accum,signs)]
    assert all(x>0 and x%(1<<(k-1))==0 for x in accum)
    return [x>>(k-1) for x in accum]


def polynomials(k,q):
    X = [x**q for x in range(1,k)]
    coeff = coeffs(k,q)
    P = Poly.from_dict({q*i:v for i,v in enumerate(coeff)}, T,domain=ZZ)
    if k<=8:
        assert P.eval(k+1)==perm_vander(X+[(k+1)**q])
    # t ≠ i in the prime field, so divide out the extraneous factor T-i.
    return P, vander(X), [Poly(T**q-x,T,domain=ZZ).exquo(Poly(T-i,T,domain=ZZ))
                          for i,x in enumerate(X,1)]


def exceptions(k,verbose=False):
    P,_,_ = polynomials(k,1)
    # Retain primes dividing the constant Vandermonde factor separately.
    d = 0
    ps = []
    for q in [2,3,5,7,11,13]:
        Q,V,linear = polynomials(k,q)
        res = V*int(P.resultant(Q))
        for R in linear:
            res *= int(P.resultant(R))
        if not res:
            continue
        d = strip(gcd(d,abs(res)), k+1)
        if verbose:
            print('   q',q,'bits',d.bit_length(),'small',d if d.bit_length()<70 else '-',flush=True)
        ps.append((Q,V,linear))
        if d < 10**10:
            if all(p<=29 for p in prime_factors_small(d)) or q>=7:
                break
    assert d
    fac = prime_factors_small(d)
    assert fac is not None,(k,d)
    keep = []
    for p in fac:
        assert p < 200000,(k,p)
        for t in range(k,p-1):
            if P.eval(t)%p: continue
            if any(V%p and Q.eval(t)%p and all(R.eval(t)%p for R in Rs) for Q,V,Rs in ps):
                continue
            keep.append([p,t])
    return keep


def run(N):
    start = perf_counter()
    report = {}
    for k in range(3,N+1):
        candidates = exceptions(k,True)
        report[k] = candidates
        print('k',k,'exceptional',candidates,'seconds',round(perf_counter()-start,2),flush=True)
        with open('resultants.json','w',encoding='utf-8') as f:
            json.dump(report,f)


if __name__ == '__main__':
    run(int(sys.argv[1]))
