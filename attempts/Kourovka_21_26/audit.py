"""Audit the search logs, with an independent all-family pass on difficult entries.
The two extremal groups are built from the displayed permutations with SymPy only.
Uses no numerical approximation and never downloads additional software.
"""
from explore import build,table,eng,ptr
from catalog import entries,DATA,sources,factors
import json
from hashlib import sha256
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import numpy as np
from sympy.combinatorics import Permutation as Perm, PermutationGroup as PG

if not __debug__:
    raise RuntimeError("Assertions required.")

def permutations(n,i):
    # Right composition convention as in SymPy. Treat each group separately,
    # independent of the input parser, pc engine, bit packing and orbit reduction.
    if (n,i)==(336,208):
        g=PG(Perm(1,4,6,8,5,2,7,3),Perm(1,3,8,6,5,4,7))
    else:
        assert (n,i)==(720,767)
        g=PG(Perm(2,3)(4,6,7)(5,8),Perm(1,2,3)(4,8,5,7))
    el=list(g.generate_schreier_sims())
    assert len(el)==g.order()==n
    pos={x:j for j,x in enumerate(el)}
    # Conjugate actual Sylow members explicitly using the permutation action.
    def get(p,a):
        S=list(g.sylow_subgroup(p).generate_schreier_sims())
        assert len(S)==a
        whole=np.array([[pos[x*h*~x] for h in S] for x in el],dtype=np.int32)
        return whole
    # For each Sylow, the direct conjugations by *all* group elements are
    # recovered using the orbit of its image in S_n.
    vals=np.array([x.array_form for x in el],dtype=np.uint8)
    bucket={bytes(x):j for j,x in enumerate(vals)}
    inv=np.argsort(vals,axis=1)
    def conjugate(S):
        ans=vals[np.arange(n)[:,None,None],vals[S][None,:,:].take(inv,axis=2)[0].transpose(1,0,2)]
        return np.fromiter((bucket[bytes(z)] for z in ans.reshape(-1,vals.shape[1])),
                           dtype=np.int32).reshape(n,len(S))
    return get,conjugate

def from_table(n,c):
    # For other examples use the constructed group law, but validate its identity,
    # inverses and associativity on a generating set. This suffices by induction
    # on right-factor word length. Sylows here use a different greedy search.
    build(n,c)
    M=table(n).astype(np.int32)
    e=np.arange(n)
    assert (M[0]==e).all() and (M[:,0]==e).all()
    inv=(M==0).argmax(axis=1)
    assert (M[e,inv]==0).all() and (M[inv,e]==0).all()
    def subgroup(gens,limit):
        reached={0}
        old=[0]
        for a in old:
            for b in gens:
                x=int(M[a,b])
                if x not in reached:
                    reached.add(x)
                    if len(reached)>limit:
                        return None
                    old.append(x)
        return reached
    gens=[]
    cur={0}
    for x in reversed(range(n)):
        if x not in cur:
            gens.append(x)
            cur=subgroup(gens,n)
            assert np.array_equal(M[M,x],M[:,M[:,x]])
        if len(cur)==n:
            break
    assert len(cur)==n
    def conjugate(S):
        return M[M[:,S],inv[:,None]]
    def get(p,a):
        cur={0}
        sg=[]
        for x in reversed(range(n)):
            if x in cur:
                continue
            nxt=subgroup(sg+[x],a)
            if nxt and a%len(nxt)==0:
                sg.append(x)
                cur=nxt
                if len(cur)==a:
                    break
        assert len(cur)==a
        return conjugate(sorted(cur))
    return get,conjugate

def check(d,c,extreme):
    n=d['n']
    get,conjugate=permutations(n,d['i']) if extreme else from_table(n,c)
    ordinary=[]; prescribed=[]
    for row in d['primes']:
        ps=set(tuple(sorted(k)) for k in get(row['p'],row['a']).tolist())
        assert len(ps)==row['nS']
        choices=[]
        targets=[]
        for P in ps:
            s=frozenset(P)
            inter=[s.intersection(t) for t in conjugate(list(P)).tolist()]
            latt=set(inter)
            mins={x for x in latt if not any(y<x for y in latt)}
            assert len(mins)==row['m'] and sorted(set(map(len,mins)))==row['sizes']
            assert len(frozenset.intersection(*latt))==row['core']
            mask=sum(1<<j for j,x in enumerate(inter) if x in mins)
            assert mask.bit_count()==row['successes']
            choices.append(mask)
            for target in mins:
                targets.append(sum(1<<j for j,x in enumerate(inter) if x==target))
        ordinary.append(choices)
        prescribed.append(targets)
    for arr,key in ((ordinary,'ordinary'),(prescribed,'prescribed')):
        cs=Counter()
        for family in product(*arr):
            mask=(1<<n)-1
            for x in family:
                mask &= x
            cs[mask.bit_count()]+=1
        assert [min(cs),max(cs)]==d[key][:2]
        assert sum(cs.values())==d[key][2]*max(r['nS'] for r in d['primes'])
        if extreme:
            print(n,d['i'],key,'full histogram',dict(sorted(cs.items())),flush=True)

def main():
    hashes={name:h for h,name in (s.split() for s in (DATA/'SHA256SUMS').read_text().splitlines())}
    assert set(hashes)==set(sources())
    for f,h in hashes.items():
        assert sha256((DATA/f).read_bytes()).hexdigest()==h
    raw=Path('catalog_results.jsonl').read_bytes()
    data=[json.loads(s) for s in raw.splitlines()]
    assert len(data)==21245 and len({d['n'] for d in data})==163
    assert sum(d['perm'] for d in data)==208
    assert len({(d['n'],d['i']) for d in data})==len(data)
    assert sum(sum(r['nS']>1 for r in d['primes'])>=3 for d in data)==213
    no_core=0
    for d,(n,i,c) in zip(data,entries(),strict=True):
        assert (d['n'],d['i'],d['perm'])==(n,i,isinstance(c,str))
        rows=d['primes']
        assert [(r['p'],r['a']) for r in rows]==sorted((p,p**k) for p,k in Counter(factors(n)).items())
        assert sum(n-r['successes'] for r in rows)<n
        for key in ('ordinary','prescribed'):
            assert d[key][0]>0
            assert prod(r['nS']*(1 if key=='ordinary' else r['m']) for r in rows)==max(r['nS'] for r in rows)*d[key][2]
        exceptional=any(r['sizes']!=[r['core']] for r in rows)
        no_core+=exceptional
        extreme=(n,i) in {(720,767),(336,208)}
        if exceptional or extreme:
            check(d,c,extreme)
    assert no_core==18
    for key,loops,total,ratio in [('ordinary',88483,3910884,Fraction(1,4)),
                                  ('prescribed',94402,4076091,Fraction(20,336))]:
        assert sum(d[key][2] for d in data)==loops
        assert sum(d[key][2]*max(r['nS'] for r in d['primes']) for d in data)==total
        assert min(Fraction(d[key][0],d['n']) for d in data)==ratio
    print('Checked 41 input hashes, 21245 records and all families for 19 selected groups.')
    print('Search file SHA256',sha256(raw).hexdigest())

if __name__=='__main__':
    main()
