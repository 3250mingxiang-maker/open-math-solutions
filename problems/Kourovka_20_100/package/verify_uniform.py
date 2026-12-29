"""Finish every exceptional triple in resultants.json, including k>n/2.

No Monte Carlo steps. After symmetry reduction every search returns an
explicit matching that is checked, or the program raises an exception.
"""
import json
from math import gcd
from explore import prime
from sieve import perm_vander
from verify_blocks import exhaustive


def check(N):
    with open('resultants.json',encoding='utf-8') as f:
        candidates = json.load(f)
    assert set(candidates)=={str(k) for k in range(3,N+1)}
    count = cases = reps = algebraic = 0
    for k in range(3,N+1):
        for p,t in candidates[str(k)]:
            cases+=1
            assert prime(p) and k <= t <= p-2
            B=list(range(1,k))+[t]
            if p <= 23:
                total, checked=exhaustive(p,B)
                print('k',k,'p',p,'t',t,'sets',total,'orbits',checked,flush=True)
                count+=total
                reps+=checked
            else:
                for q in range(8,p-1):
                    if gcd(q,p-1)>1:
                        continue
                    C=[pow(x,q,p) for x in B]
                    assert len(set(C))==k
                    value=perm_vander(C)%p
                    if value:
                        print('k',k,'p',p,'t',t,'power',q,'permanent mod p',value,flush=True)
                        algebraic+=1
                        break
                else:
                    raise AssertionError((k,p,t))
    print('PASS k <=',N,'exceptions',cases,'algebraic',algebraic,'sets',count,'orbits',reps)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    check(20)
