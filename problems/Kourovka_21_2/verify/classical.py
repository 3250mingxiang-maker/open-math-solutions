"""Extend the order cutoff using just upper bounds on classical prime graphs."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import json
from sympy import primerange,divisors
from explore import fac,load,order
from families import Row, factors
from simple_orders import simple_divisors
from sieve import forced_primes,gl


def partitions(n,start=1):
    if not n:
        yield ()
    for a in range(start,n+1):
        for tail in partitions(n-a,a):
            yield (a,)+tail


@lru_cache(None)
def tori(kind,n):
    # Signed parts encode the factors q^i - sign.
    if kind in ('L','U'):
        e=1 if kind=='L' else -1
        return [tuple((i,e**i) for i in v) for v in partitions(n)]
    result=set()
    for v in partitions(n):
        for j in range(1<<len(v)):
            if kind=='D+' and j.bit_count()%2:continue
            if kind=='D-' and not j.bit_count()%2:continue
            result.add(tuple(sorted((i,(-1)**((j>>a)&1)) for a,i in enumerate(v))))
    return sorted(result)


def row_for(kind,n):
    if kind in ('L','U'):
        s=1 if kind=='L' else -1
        return Row(kind+str(n),n if s==1 else 2*(n-(n+1)%2),n*(n-1)//2,
                   tuple(i*s**i for i in range(2,n+1)),n,s)
    if kind=='BC':
        return Row('S'+str(2*n),2*n,n*n,tuple(range(2,2*n+1,2)),2)
    s=1 if kind=='D+' else -1
    return Row(kind+str(n),2*n-(2 if s==1 else 0),n*(n-1),tuple(range(2,2*n,2))+(s*n,),4,s)


def names(kind,n,q):
    if kind=='BC':
        return ['S%d(%d)'%(2*n,q)]+(['O%d(%d)'%(2*n+1,q)] if q%2 else [])
    if kind in ('L','U'):
        return [kind+str(n)+'('+str(q)+')']
    return ['O%d%s(%d)'%(2*n,kind[1],q)]


def edges(kind,n,q,p,F):
    row=row_for(kind,n)
    den=row.z(q)
    if kind in ('L','U'):den*=q-row.sign
    out=set()
    for tt in tori(kind,n):
        m=prod(q**i-s for i,s in tt)
        assert m%den==0
        support=[r for r in F if (m//den)%r==0]
        out.update(r*s for r,s in combinations(support,2))
    for r in F:
        if r==p:continue
        if r==2:
            out.add(r*p)
            continue
        if kind in ('L','U'):
            good=any(pow(q*row.sign,i,r)==1 for i in range(1,n-1))
        else:
            ix=n-1 if kind=='BC' else n-2
            good=any(pow(q,2*i,r)==1 for i in range(1,ix+1))
        if good:out.add(r*p)
    return out


def candidates(N,F,E,db):
    forced,why=forced_primes(N,E,False)
    if not forced:return dict(reason='no pair',left=[['unknown']])
    pos=prod(forced)
    left=[]
    count=Counter()
    for g,m,o in simple_divisors(N,db,F):
        if m==N:continue
        count['orders']+=1
        if m%pos:continue
        if g in db and any(r*s not in E and r*s in db[g] for r,s in combinations(F,2)):
            count['spectrum']+=1
            continue
        for j in divisors(gcd(N//m,o)):
            k=N//m//int(j)
            bad=next(((r,a,s) for r,a in fac(k).items() for s in F
                      if s!=r and m%s==0 and r*s not in E and gl(r,a)%m),None)
            if bad:count['action']+=1
            else:left.append((g,int(j),k))
    return dict(reason=why,forced=forced,stats=dict(count),left=left)


def catalog(limit):
    # For n>=4, q^nu <= N and nu>=6. A tighter cutoff for q follows
    # from N >= q^15/16 for all remaining families. See solution.md.
    qmax=1
    while (qmax+1)**15<=16*limit:qmax+=1
    for p in primerange(2,qmax+1):
        q,f=p,1
        while q<=qmax:
            for kind,start in [('L',4),('U',4),('BC',3),('D+',4),('D-',4)]:
                n=start
                while q**row_for(kind,n).nu<=limit:
                    row=row_for(kind,n)
                    N=row.size(q)
                    if N<=limit:yield kind,n,p,f,row,N
                    n+=1
            q*=p
            f+=1


def run(limit=10**60):
    db,_=load(28,32)
    reports=json.loads(Path('sieve.json').read_text('utf8'))
    stats=Counter()
    records={}
    problems=[]
    for kind,n,p,f,row,N in catalog(limit):
        q=p**f
        F=factors(row,p,f)
        E=edges(kind,n,q,p,F)
        labels=names(kind,n,q)
        todo=[]
        for s in labels:
            if s in db:
                assert order(db[s])==N
                assert all(r*t in E or r*t not in db[s] for r,t in combinations(F,2)),s
            stats['names']+=1
            if s in reports or s=='L4(2)':
                stats['previous']+=1
            else:todo.append(s)
        if not todo:continue
        v=candidates(N,F,E,db)
        for s in todo:
            records[s]=v
            stats[v['reason']]+=1
            if v['left']:problems.append((N,s,v['left'][:6]))
    print(dict(stats),'open:',len(problems))
    for t in sorted(problems)[:25]:print(t)
    if not problems:
        Path('classical.json').write_text(json.dumps(dict(limit=limit,totals=stats,targets=records),
                                                    separators=(',',':')),encoding='utf8')
    return problems


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    assert not run()
