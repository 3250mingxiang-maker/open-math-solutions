"""Extend the single-class check, retaining all exceptional primes explicitly."""
from math import gcd
from time import perf_counter
from sieve import perm_vander, vander, strip, prime_factors_small
from verify_blocks import exhaustive
import sys,json


def extra(k):
    start=perf_counter()
    B=list(range(1,k+1))
    d=strip(perm_vander(B),k+1)
    print('k',k,'P1 stripped bits',d.bit_length(), 'seconds',round(perf_counter()-start,2),flush=True)
    for q in [2,3,5,7,11,13,17,19]:
        if d == 1:
            break
        if d < 10**10 and all(p<=29 for p in prime_factors_small(d)):
            break
        C=[x**q for x in B]
        V=vander(C)
        if V%d:
            d=gcd(d,V*perm_vander(C))
        print('q',q,'residual',d, 'seconds',round(perf_counter()-start,2),flush=True)
    fac=prime_factors_small(d)
    assert fac is not None
    rows=[]
    for p in fac:
        assert p<=31,(k,p)
        size,reps=exhaustive(p,B)
        rows.append([p,size,reps])
    print('PASS k',k,'exceptions',rows,'seconds',round(perf_counter()-start,2),flush=True)
    return rows


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    data={}
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        data[k]=extra(k)
        with open('higher.json','w',encoding='utf-8') as out:
            json.dump(data,out)
