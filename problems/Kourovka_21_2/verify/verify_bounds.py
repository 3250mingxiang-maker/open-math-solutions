"""Reproduce the finite checks used in solution.md, with exact integer arithmetic."""
from collections import Counter
from itertools import combinations
from math import factorial, gcd, prod
from pathlib import Path
import json
import re
from sympy import primerange, divisors
from explore import fac, load, order
from simple_orders import SPORADIC, lie_orders, simple_divisors
from sieve import forced_primes, gl, options
from alternating_check import verify as verify_alternating


def verify_large_rank():
    ph=list(range(1001))
    for p in primerange(2,1001):
        for a in range(p,1001,p):
            ph[a]-=ph[a]//p
    for n in range(160,1000):
        penalty=(8*n-1).bit_length()
        # Ignore the two largest contributions, allowing for two exceptional
        # blocks. Use 0 if even the individual lower estimate is negative.
        weights=sorted(max(0,ph[i]-penalty) for i in range(n//2+1,n))
        assert sum(weights[:-2])>28*n, n
        assert len([i for i in range(n//2+1,n+1) if i%2])>=40
        for step in [1,2]:
            # Thresholds are quoted as exact rational numbers in the writeup.
            D=step*n
            assert 100*(D+2)*D*39 < 115*(D-4)**2*37
    print('160..999: totient sums after two omissions exceed 28n')


def bounded_catalog(db,limit):
    """Called at 10**12. For Lie type q^v divides the order and v>=1.
    L2 has order >= q^3/3 for q>=4. Remaining ordinary types have v>=3.
    Suzuki has q^2 but p=2, so the same bound on p works for it.
    """
    assert limit==10**12
    entries={g:order(db[g]) for g in SPORADIC+["2F4(2)'"] if order(db[g])<=limit}
    for n in range(5,17):
        if factorial(n)//2<=limit: entries['A'+str(n)]=factorial(n)//2
    assert factorial(17)//2>limit and 15000**3>3*limit
    for p in primerange(2,15001):
        bound,q=0,1
        while q*p<=limit:
            bound+=1
            q*=p
        for f in range(1,bound+1):
            for g,m,_ in lie_orders(p,f,bound//f):
                if m<=limit:
                    assert g not in entries
                    entries[g]=m
    return entries


def extra_check(g,n,db):
    """Only use disconnection between R and n/R, plus CFSG orders."""
    typ,qstr=g.split('(')
    q=int(qstr[:-1])
    if typ in ('L3','U3'):
        eps=1 if typ=='L3' else -1
        R=(q*q+eps*q+1)//gcd(3,q-eps)
    elif typ=='S4':
        R=(q*q+1)//gcd(2,q-1)
    elif typ=='Sz':
        R=q*q+1
    else:
        raise ValueError(g)
    assert n%R==0 and gcd(R,n//R)==1
    def crosses(p,r):
        return (R%p==0)!=(R%r==0)
    allowed={p*r for p,r in combinations(fac(n),2) if not crosses(p,r)}
    forced,why=forced_primes(n,allowed,False)
    assert forced and why=='pairs',g
    records=[]
    for t,m,o in simple_divisors(n,db):
        if m==n or m%prod(forced): continue
        for j in divisors(gcd(n//m,o)):
            k=n//m//int(j)
            witness=next(((p,a,r) for p,a in fac(k).items() for r in fac(m)
                          if crosses(p,r) and gl(p,a)%m),None)
            assert witness,(g,t,j,k)
            records.append((t,int(j),k,witness))
    return dict(R=R,forced=forced,rejections=records)


def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    db,sp=load(alt=28,lin=32)
    reports=json.loads(Path('sieve.json').read_text('utf-8'))
    assert {s for s in sp if not s.startswith('L2(')}==set(reports)
    assert set(SPORADIC)<=reports.keys() and len(set(SPORADIC))==26
    for s,v in reports.items():
        assert options(s,db[s],db)==v and v['forced'] and not v['left'], s
        assert v['stats'].get('indices',0)==v['stats'].get('cyclic',0)+v['stats'].get('action',0)
    print('Sieve replay:',len(reports),'targets including all 26 sporadics;',
          dict(Counter(v['reason'] for v in reports.values())))
    catalog=bounded_catalog(db,10**12)
    rest={}
    l2=0
    for g,n in catalog.items():
        if g.startswith('L2('):
            l2+=1
        elif g in reports:
            assert order(db[g])==n
        else: rest[g]=extra_check(g,n,db)
    print('CFSG list through 10^12:',len(catalog),'nonabelian names,',l2,'L2 labels,',
          len(catalog)-l2-len(rest),'in sieve,',len(rest),'using component orders')
    print('Additional cases requiring the action test:',[g for g,v in rest.items() if v['rejections']])
    Path('bounded.json').write_text(json.dumps(dict(total=len(catalog),l2=l2,
        tabulated=len(catalog)-l2-len(rest),additional=rest),indent=2),encoding='utf-8')
    verify_alternating()
    verify_large_rank()
    print('All finite checks passed.')


if __name__=='__main__':
    main()
