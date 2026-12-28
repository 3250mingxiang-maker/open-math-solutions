"""Find explicit witnesses to the inequalities of the Fourier argument.

beta, eta, gamma, rate, a and the endpoints of density intervals are in
thousandths. z and t are in hundredths. e is in hundred-thousandths.
See audit_threshold.py for a separate rational verification.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from math import isqrt

DENSITY = (0, 100, 200, 300, 400, 450, 500)


@lru_cache(None)
def deficit(gamma, beta):
    """Lower bound for all iterated lifted sumsets, including the last layer."""
    assert 900 <= beta <= 1000 and beta < gamma <= 1800
    worst = 0
    for p in range(beta, 2*beta+1):
        # p/1000 <= |P|/c <= (p+1)/1000, with the last cell open-ended.
        t = max(0, 2*beta-p-1)
        # Bounds on |P+T| in units of c/6000.
        low = max(4*p+max(2*p,6*t), min(max(6*p,24*t),6*p+3*t,9*gamma))
        worst = max(worst, 12*gamma-6*(p+t))
        for twice, cross in ((6*t,18*t), (min(6*gamma,9*t),6*t+min(6*gamma,9*t))):
            cross = min(12*gamma,max(low,cross))
            subtotal = twice + cross
            for r in range(2,7):
                final = min(12*gamma, max((4*r+2)*p,cross+4*p*(r-2)))
                worst = max(worst, 12*gamma*r-subtotal-final)
                subtotal += min(12*gamma,cross+4*p*(r-1))
            assert final == 12*gamma
    return 10*((100*worst+12*gamma-1)//(12*gamma))


def infer(gamma, D, rate, eta, e, lo, hi):
    """Find a chain of certified Fourier coefficient bounds or give up."""
    U = 3*rate*100000*100**3

    def best(t=0):
        a, zbest = 0, 0
        for z in ([100] if lo == 0 else range(max(40,90-hi//10),101)):
            d = max(0, z-t)
            if not t:
                B = eta*(2*100000*z**3-3*e*100*z*z)
            else:
                cost = ((2*D+1000)*z*z+999)//1000+d*d
                B = gamma*(2*100000*(z**3-d**3)-3*e*100*cost)
            v = min(((x*1000*B-(10*z-1000+x)**2*U)*1000**2)//(x*(1000-x)*U)
                    for x in ((hi,) if lo == 0 else (lo,hi)))
            if v >= (a+1)**2:
                a, zbest = isqrt(v), z
        return a,zbest

    a,z = best()
    steps = []
    assert D % 10 == 0
    while 0 < a <= 1000 and e <= 26*a:
        steps.append((a,z))
        t = min(100,155*a//1000)
        assert t
        if gamma*(100000*(200*t-t*t)-e*100*((2*D//10+200)-t)) > rate*100000*100**2:
            return steps
        next_a,z = best(t)
        if next_a <= a:
            break
        a = next_a
    return []


@lru_cache(None)
def menu(gamma, beta, eta):
    """An unsuccessful trial contributes no bound. Each successful one
    includes all the data needed to verify it without rerunning the search.
    """
    D = deficit(gamma, beta)
    table = []
    for rate in range(825, gamma, 25):
        assert eta <= rate
        row = []
        for left,right in zip(DENSITY,DENSITY[1:]):
            lo, hi = 0, 18000
            steps = []
            while hi-lo > 16:
                e = (lo+hi)//2
                answer = infer(gamma,D,rate,eta,e,left,right)
                if answer:
                    steps = answer
                    lo = e
                else:
                    hi = e
            if not steps:
                break
            row.append((lo,steps))
        if len(row) != len(DENSITY)-1:
            break
        table.append((rate,row))
    return table


def select(gamma, b, c, n, x, v):
    """Return the data for one applicable rate, or None."""
    for beta,eta in ((1000,710), (950,700)):
        if x*1000 < 2*beta*c or v*1000 < 2*eta*c:
            continue
        for rate,row in reversed(menu(gamma,beta,eta)):
            if all(max(1000*b,a*n)*e >= rate*c*100000
                   for a,(e,_) in zip(DENSITY,row)):
                return (gamma,beta,eta,rate),row
        return None
    return None
