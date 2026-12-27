"""Finite arithmetic checks in the proof for all alternating targets.

Only the sporadic orders are needed from tables.json. These checks do not infer
the classification or the large-degree estimates by extrapolation.
"""
from math import factorial, prod
from collections import Counter
from sympy import primerange
from explore import load, fac
from simple_orders import simple_divisors


def verify():
    db,_=load(alt=13,lin=11)
    a=factorial(999)//2
    factors=Counter()
    for i in range(2,1000): factors.update(fac(i))
    factors[2]-=1
    assert prod(p**j for p,j in factors.items())==a
    options=list(simple_divisors(a,db,factors,alternating=False))
    for n in range(13,1000):
        ps=list(primerange(n//2+1,n+1))
        assert len(ps)>=2
        required=prod(ps)
        N=factorial(n)//2
        assert not any(t%required==0 and N%t==0 for g,t,o in options),n
    print('13..999: no nonalternating socle passes the large-prime order test;',len(options),
          'nonalternating entries dividing 999!/2')
    primes=list(primerange(3,80))
    for excluded in [2]+primes:
        bits=1
        for p in primes:
            if p!=excluded:
                bits |= bits<<p
        assert all((bits>>t)&1 for t in range(28,351)),excluded
    print('28..350: distinct odd primes <=79 suffice with any one omitted')
    for n in range(29,64):
        t=min(primerange(n//2+1,n+1))
        # floor(log_2 n) is enough because the dimension is an integer.
        assert factorial(t)//2 > n**(n.bit_length()-1)
    print('29..63: alternating socle exceeds the linear action bound')


if __name__=='__main__':
    verify()
