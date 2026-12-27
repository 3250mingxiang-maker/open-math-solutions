"""Necessary conditions on an almost simple quotient. All rejections use integers."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import gcd, prod
import re,json
from pathlib import Path
from explore import load, order, fac, match, mult, psl2, divisors, totient
from simple_orders import simple_divisors


@lru_cache(None)
def gl(p,a):
    return p**(a*(a-1)//2)*prod(p**i-1 for i in range(1,a+1))


def action_fail(k,t,tc,c,primes):
    # P in Syl_p(kernel); its normalizer surjects onto X, so if T cannot be
    # a section of Aut(P), the centralizer maps onto a subgroup containing T.
    for p,a in fac(k).items():
        if gl(p,a)%t==0: continue
        ds=tc if tc else [r for r in primes if t%r==0]
        if any(d%p and p*d not in c for d in ds): return True
    return False


def forced_primes(n,c,allow_counts=True):
    """Return primes forced into a single simple chief factor, and the reason."""
    F=fac(n)
    pairs=[(r,s) for r,s in combinations(F,2)
           if r*s not in c and all((p**i-1)%q**F[q]
           for p,q in ((r,s),(s,r)) for i in range(1,F[p]+1))]
    if pairs:
        # At the first chief factor containing a vertex, all vertices in
        # its connected component occur. Use the heaviest component.
        import networkx as nx
        comp=max(nx.connected_components(nx.Graph(pairs)),key=lambda v:prod(v))
        return sorted(comp),'pairs'
    if allow_counts:
        for r in sorted(F,reverse=True):
            if F[r]!=1:continue
            if all(n%e!=0 or n*(r-1)>r*e*mult(c,r) or
                   match({int(d):int(totient(d)) for d in divisors(e)},c)[0]>0
                   for e in divisors(r-1)):
                return [r],'cyclic automizer'
    return [],'none'


def options(s,c,db):
    n=order(c)
    primes=sorted(fac(n))
    forced,reason=forced_primes(n,c)
    stats=Counter()
    left=[]
    for g,t,o in simple_divisors(n,db):
        if t==n: continue
        stats['divisors']+=1
        m=n//t
        if t%prod(forced):
            stats['forced_primes']+=1
            continue
        if g not in db and g.startswith('L2('):
            db[g]=psl2(int(g[3:-1]))
        a=db.get(g)
        if a and not set(a)<=set(c):
            stats['spectrum']+=1
            continue
        for j in divisors(gcd(m,o)):
            j=int(j)
            k=m//j
            stats['indices']+=1
            if j>1 and all(p*mult(c,p)<(p-1)*n for p in fac(j)):
                stats['cyclic']+=1
                continue
            if action_fail(k,t,a,c,primes):
                stats['action']+=1
                continue
            if j==1 and a and match(a,c)[0]:
                stats['simple_flow']+=1
                continue
            if j==2 and re.fullmatch('A[0-9]+',g) and g!='A6' and 'Sym'+g[1:] in db:
                if match(db['Sym'+g[1:]],c)[0]:
                    stats['symmetric_flow']+=1
                    continue
            if a and any(k*mult(a,d)>mult(c,d) for d in a):
                stats['partial_mass']+=1
                continue
            if sum(v for d,v in c.items() if gcd(d,t*j)==1)>k:
                stats['kernel']+=1
                continue
            # For a prime-power outer quotient, every element outside T has
            # order divisible by this prime, in addition to such elements of T.
            if len(fac(j))==1:
                p=next(iter(fac(j)))
                if k*(t*(j-1)+(mult(a,p) if a else 0))>mult(c,p):
                    stats['outer_mass']+=1
                    continue
            left.append([g,j,k,'profile' if a else 'order only'])
    return {'forced':forced,'reason':reason,'stats':dict(stats),'left':left}


def main():
    db,sp=load(alt=28,lin=32)
    data={}
    counts=Counter()
    for s in sp:
        if s.startswith('L2('):continue
        n=order(db[s])
        assert any(name==s and t==n for name,t,o in simple_divisors(n,db)),s
        dt=options(s,db[s],db)
        data[s]=dt
        counts.update(dt['stats'])
        if not dt['forced'] or dt['left']:
            print(s,'forced',dt['forced'],'remaining',dt['left'])
    print('targets',len(data),'with forced primes',sum(bool(v['forced']) for v in data.values()),
          'closed by sieve',sum(bool(v['forced']) and not v['left'] for v in data.values()))
    print(dict(counts))
    Path('sieve.json').write_text(json.dumps(data,indent=2),encoding='utf-8')


if __name__=='__main__':
    main()
