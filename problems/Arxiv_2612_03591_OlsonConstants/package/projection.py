"""Check restrictions for orders between the two uniform ranges.
The prime-subgroup test is proved in projection.md. The output is a
compact list of checkable reasons. No failed test counts as an exclusion.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
import argparse
import json
from math import comb, gcd, isqrt
from pathlib import Path

from census import bound, smith, verify_cyclic


def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def cost(h, v, ell):
    assert h % v == 0 and ell > 0
    if h == v:
        return 0
    if ell == 1:
        return h+v-1
    if ell == 2:
        return 5 if v == 2 else 4*v-1
    if v == 2:
        return 1
    d = 7 if h == 2*v else 2 if gcd(h,30) == 1 else 3
    if v > 2:
        k = max(1, (h+5-3*v)//4)
        d = max(d, 2*ell*(v-(ell-2)*k)-1)
    return d


def via_prime(p, h, q, m):
    c = 0 if q else -1
    # Beyond this range the quadratic part is negative.
    for t in range((2*m-c)//h, 0, -1):
        if (2*m-c-h*t)*t-cost(h,1<<q,t) >= 2*p-1:
            return t
    return 0


def balanced(v,m,r):
    if m<=2*r:
        return False
    for k in range(m%2,min(m,v)+1,2):
        if min(k,v-k)<m-2*r:
            continue
        # The paired coordinates already force (m-k)/2 negatives.
        radius=r-(m-k)//2
        if v*sum(comb(k,j) for j in range(radius+1))>=1<<k:
            return False
    return True


def switch(v,m,p):
    if v<4 or m*m<2*v*p:
        return 0
    t = (m+v//2)//v
    b = abs(m-v*t)
    B = p-1-t*m+v*t*t//2
    if not t or B<0:
        return 0
    R,J = (t,b-3*B) if m<v*t else (t+1,v//2-B)
    if t*J>B and min(b-v//4,v*t//2)>2*B+R:
        return t
    return 0


def result(g, n, m):
    q = sum(x % 2 == 0 for x in g)
    facts = list(primes(n))
    if len(facts) == 1:
        if sum(x-1 for x in g) < m:
            return ['generators']
        if facts[0] != 2 and g[-1] == facts[0]:
            return ['field']
    if facts[0] == 2 and len(facts) == 2 and n % 4 != 0 and g[-1] == 2*facts[1]:
        return ['binary-field']
    if len(facts) == 2 and facts[0] == 2 and (n >> q) % 2:
        r = sum((x//2 if x % 2 == 0 else x)-1 for x in g)
        if r < m and 2**m > (1<<q)*sum(comb(m,i) for i in range(r+1)):
            return ['cover']
        if balanced(1<<q,m,r):
            return ['balance']
    if len(facts) == 2 and facts[0] == 2 and g[-1] == 2*facts[1]:
        odd = n >> q
        t = via_prime(odd,1<<q,q,m)
        if t:
            return ['parity',t]
        t = switch(1<<q,m,odd)
        if t:
            return ['switch',t]
    for p in reversed(facts):
        if p != 2:
            t = via_prime(p,n//p,q,m)
            if t:
                return ['prime',p,t]
    return []


def calculate(first, last):
    proof = []
    sizes = Counter()
    orders = []
    for n in range(first,last+1):
        cyc = bound(n)
        verify_cyclic(n,cyc)
        passed = True
        for g in smith(n):
            goal = len(cyc)+1
            t = isqrt(2*n-1)
            if len(g)>1 and n%2 and t%5==2 and t*(t+1)==2*n+6:
                assert len(cyc)==t
                goal -= 1
            how = result(g,n,goal)
            sizes[how[0] if how else 'untreated'] += 1
            if not how:
                passed = False
            proof.append([list(g), goal, how])
        if passed:
            orders.append(n)
    print('Interval',first,last,'types',len(proof),'all types covered at',len(orders),'orders')
    print('Reasons',dict(sizes))
    return dict(first=first,last=last,proof=proof)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',type=Path)
    parser.add_argument('--first',type=int,default=324)
    parser.add_argument('--last',type=int,default=4557)
    args = parser.parse_args()
    data = calculate(args.first,args.last)
    if args.write:
        with args.write.open('x') as f:
            print(json.dumps(data,separators=(',',':')),file=f)
    else:
        tab = Path(__file__).resolve().with_name('projection.json')
        assert data == json.loads(tab.read_text())


if __name__ == '__main__':
    main()
