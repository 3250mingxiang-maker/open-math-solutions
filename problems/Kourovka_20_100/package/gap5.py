"""Extend Section 15.3 using the gap restriction (16). Single-threaded."""
import sys
import time
from center_holes import extra, g
from short_complement import prime, coefficients

def verify(lo, hi):
    assert 2049 <= lo <= hi <= 16384
    small = g.primorial(16384)
    odd = [i for i in range(3, 16385, 2) if prime(i)]
    E = [g.mpz(1)]
    t = time.perf_counter()
    pairs = centered = extras = 0
    for d in range(1, hi+1):
        E = [E[0]] + [x+d*y for x,y in zip(E[1:]+[0], E)]
        if d < lo:
            continue
        last = (d - 2*(d%2))//4
        for j in list(range(2, last+1)) + ([] if d%2 else [d//2]):
            pairs += 1
            centered += 2*j == d
            residual = g.gcd(E[j], extra(E,j) if 2*j == d else E[d-j])
            while residual > 1:
                fac = g.gcd(residual, small)
                if fac == 1:
                    break
                residual //= fac
            if residual == 1:
                continue
            extras += 1
            forced = 8
            for q in odd:
                row = coefficients(d,q,int(residual))
                if g.gcd(residual,int(row[j]),int(row[d-j])) == 1:
                    forced *= q
                if forced >= residual:
                    break
            assert forced >= residual, (d,j,residual)
            print("extra",d,j,residual,q,forced, flush=True)
        if d%128 == 0 or d == hi:
            print("through",d,"pairs",pairs,"centers",centered,"extra",extras,
                  "seconds",round(time.perf_counter()-t,2),flush=True)
    assert centered == hi//2-(lo-1)//2
    assert pairs == centered+sum((d-2*(d%2))//4-1 for d in range(lo,hi+1))
    print("PASS gap", lo, hi, "pairs",pairs,"centers",centered,"extra",extras)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    verify(*map(int, sys.argv[1:]))

