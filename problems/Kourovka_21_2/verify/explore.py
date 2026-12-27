"""Exact integer order-matching and quotient searches for Kourovka 21.2."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from math import gcd, factorial, lcm, prod, isqrt
import json
import re

import networkx as nx
from sympy import factorint, totient, divisors, primerange


@lru_cache(None)
def certify_prime(p):
    """Lucas criterion with recursive verification of the factors of p-1."""
    if p<10000:
        return p>=2 and all(p%d for d in range(2,1+isqrt(p)))
    if p%2==0:return False
    F=fac(p-1)
    # One generator of order p-1 suffices. Stop on a Fermat witness.
    for a in range(2,p):
        if pow(a,p-1,p)!=1:return False
        if all(pow(a,(p-1)//r,p)!=1 for r in F):return True
    return False


@lru_cache(None)
def fac(n):
    F={int(p):int(a) for p,a in factorint(n).items()}
    if prod(p**e for p,e in F.items())!=n or not all(e>0 and certify_prime(p) for p,e in F.items()):
        raise ArithmeticError(f'Uncertified factorization of {n}')
    return F


def order(c):
    return sum(c.values())


def product(a,b):
    out = Counter()
    for d, u in a.items():
        for e, v in b.items():
            out[lcm(d,e)] += u*v
    return dict(out)


def nil_min(n):
    c = {1:1}
    for p,a in fac(n).items():
        c = product(c,{1:1,p:p**a-1})
    return c


def psl2(q):
    assert len(fac(q))==1 and q>=4
    p = next(iter(fac(q)))
    d = gcd(2,q-1)
    c = {1:1,p:q*q-1}
    for sign in (-1,1):
        for m in divisors((q+sign)//d):
            if m != 1:
                c[int(m)] = q*(q-sign)//2 * int(totient(m))
    assert order(c)==q*(q*q-1)//d
    return c


def alternating(limit):
    # Track parity by the cycle containing a marked point.
    tab = [({1:1},{})]
    for n in range(1,limit+1):
        now = (Counter(), Counter())
        ways = 1
        for length in range(1,n+1):
            for parity,counts in enumerate(tab[n-length]):
                for d,x in counts.items():
                    now[(parity+length-1)%2][lcm(d,length)] += x*ways
            ways *= n-length
        tab.append(now)
        if n>=5:
            assert order(now[0])==order(now[1])==factorial(n)//2
            yield n,dict(now[0]),dict(now[0]+now[1])


def load(alt=20, lin=128):
    raw=json.loads(Path('tables.json').read_text('utf-8'))
    db={s:{int(i):j for i,j in c.items()} for s,c in raw['profiles'].items()}
    simples=set(raw['simple']) & db.keys()
    for n,an,sn in alternating(alt):
        name='A'+str(n)
        assert db.get(name,an)==an
        db[name]=an
        db['Sym'+str(n)]=sn
        simples.add(name)
    for p in primerange(2,lin+1):
        q=p
        while q<=lin:
            if q>=4:
                c=psl2(q)
                name={4:'A5',5:'A5',7:'L3(2)',9:'A6'}.get(q,'L2(%d)'%q)
                assert db.get(name,c)==c
                db[name]=c
                simples.add(name)
            q*=p
    for name,c in db.items():
        n=order(c)
        assert c.get(1)==1 and all(n%d == 0 for d in c),name
        assert all(p in c for p in fac(n)), name
        assert all(x%int(totient(d))==0 for d,x in c.items()),name
    return db,sorted(simples,key=lambda g:(order(db[g]),g))


def mult(c,d):
    return sum(v for m,v in c.items() if m%d==0)


def match(source,target,full=False):
    """Source may be a quotient, blown up by the index of its kernel in the count.
    Return (0,[]) on success. Positive deficit and a set of source orders on failure.
    The early cuts give lower bounds. full=True computes the exact maximum deficit.
    """
    n = order(target)
    scale,rem = divmod(n,order(source))
    assert rem==0
    if not full:
        for d in source:
            if d not in target:  # all actual group spectra are closed under divisibility
                assert not any(e%d==0 for e in target)
                return scale*source[d],[d]
        for d in source:
            gap = mult(source,d)*scale-mult(target,d)
            if gap>0:
                return gap, [x for x in source if x%d==0]
    graph=nx.DiGraph()
    for d,c in source.items():
        graph.add_edge('source',d,capacity=c*scale)
        for e in target:
            if e%d==0:
                graph.add_edge(d,-e,capacity=n+1)
    for e,c in target.items():
        graph.add_edge(-e,'sink',capacity=c)
    flow,(left,_)=nx.minimum_cut(graph,'source','sink')
    U=sorted(x for x in left if isinstance(x,int) and x>0)
    excess=scale*sum(source[d] for d in U)-sum(c for e,c in target.items() if any(e%d==0 for d in U))
    assert excess==n-flow
    return (n-flow, U if flow<n else [])


def main():
    db, simples = load(alt=26,lin=256)
    runs=Counter()
    same=[]; sub=[]; cp=[]; trials=[]; good=[]; near=[]; samespec=[]
    for s in simples:
        c=db[s]
        n=order(c)
        if s.startswith('L2(') and s not in ('L2(8)','L2(11)','L2(13)','L2(16)','L2(17)'):
            continue
        runs['targets']+=1
        for p in fac(n):
            if mult(c,p)*p>=n*(p-1):
                cp.append((s,p))
        for t in simples:
            m=order(db[t])
            if m>=n: break
            if n%m: continue
            runs['simple_quotients']+=1
            if match(db[t],c)[0]==0:
                sub.append((s,t))
        for g,a in db.items():
            m=order(a)
            if m==1 or n%m or g==s: continue
            if n==m:
                runs['equal_order']+=1
                gap,U=match(a,c,True)
                if gap==0:
                    same.append((s,g))
                else:
                    near.append((gap/n,s,g,gap,n,U))
                continue
            runs['product_candidates']+=1
            if not set(a)<=set(c):continue
            # A nontrivial p-part in the nilpotent cofactor forces p-singular mass.
            if any((n//m)%p==0 and (p-1)*(n//p)>mult(c,p) for p in fac(n)):
                runs['product_prime_pruned']+=1
                continue
            b=product(a,nil_min(n//m))
            runs['product_profiles']+=1
            if set(b)<=set(c):
                samespec.append((s,g,n//m))
            if not match(b,c)[0]:
                good.append([s,g,n//m])
    info=dict(counts=dict(runs),cyclic_quotients=cp,proper_simple_quotients=sub,
              equal_order_matches=same,product_matches=good,product_subspectra=samespec,
              closest=[x[1:] for x in sorted(near)[:12]])
    Path('search.json').write_text(json.dumps(info,indent=2),encoding='utf-8')
    print(dict(runs))
    print('possible prime quotients:',cp)
    print('proper nonabelian simple quotients in sample:',sub)
    print('equal-order matches:',same,'product matches:',good,'product subspectra:',len(samespec))
    print('near misses:',[x[1:] for x in sorted(near)[:6]])


if __name__=='__main__':
    main()
