"""Two exceptional circuits. Check the 32 possible paths on five last entries.

A selected triple is compared with all other positions, even when some
positions have the same freely reduced value. No group word problem oracle.
"""
if not __debug__:raise RuntimeError('assertions required')
import json
from collections import Counter
from pathlib import Path
from itertools import product
from functools import lru_cache
from verify_cycle import inv, amenable, reduce_rel, variants, check
from audit_five import parse
A=[(),(1,),(2,)]
GRIDS={57:[(),(-1,),(-1,-1),(2,-1,-1),(-1,2)],
       91:[(),(-1,),(1,-2,-1),(-2,-1),(-2,1)]}

@lru_cache(None)
def reason(w,r):
    if not w or w==r:return None
    try:return check(w,r)[0]
    except ValueError:pass
    # Further joins, still using only the two given equations.
    if len(w)>13:return None
    words={w,r}
    for level in range(2):
        extra=set()
        for a,b in product(words,(w,r)):
            for p,q in product(variants(a),variants(b)):
                if p[0]!=q[0]:continue
                z=reduce_rel(inv(p)+q)
                if z and len(z)<=12:
                    if amenable(z):return 3
                    extra.add(z)
        words.update(extra)
    return None

def test(k,signs,B,u,v,r):
    C=[()]
    for a,t in zip((u,v,u,v),signs,strict=True):
        C.append((a if t==1 else inv(a))+C[-1])
    terms=[a+b+c for a,b,c in product(A,B,C)]
    assert len(terms)==75
    def mates(i):
        return [reduce_rel(terms[i]+inv(w)) for j,w in enumerate(terms) if i!=j]
    options={i:mates(i) for i in range(75)}
    def cost(i):
        L=set(options[i])
        return (not (L.isdisjoint(((),r))),sum(len(w)>6 for w in L),i)
    for i in sorted(options,key=cost):
        if all(reason(w,r)!=None for w in sorted(set(options[i]),key=lambda w:(len(w),w))):
            results=Counter(reason(w,r) for w in options[i])
            assert sum(results.values())==74 and None not in results
            return i,results
    raise RuntimeError((k,signs))

def run():
    rows=json.loads(Path(__file__).with_name('five-grids.json').read_bytes())
    assert [i for i,q in enumerate(rows) if q[1]=='cycle']==list(GRIDS)
    total=Counter()
    for k,B in GRIDS.items():
        es=parse(rows[k][0])
        rels=set()
        for ((a,i),(b,j)) in es:rels.add(reduce_rel(A[a]+B[i]+inv(A[b]+B[j])))
        rels.discard(())
        r,=rels
        assert r=={57:(-2,-2,-1,2,1,1),91:(-2,-2,1,1,2,-1)}[k]
        U=set(product(range(3),range(5)))-set(t for pair in es for t in pair)
        free=[[j for j in range(5) if (a,j) in U] for a in range(3)]
        assert list(map(len,free))==[1,2,2]
        u,v=[inv(B[i])+B[j] for i,j in free[1:]]
        # A shared edge gives either the same ratio or its inverse.
        assert all(amenable(reduce_rel(u+w)) for w in (v,inv(v)))
        ids=[]
        for signs in product((1,-1),repeat=4):
            i,counts=test(k,signs,B,u,v,r)
            ids.append(i)
            total.update(counts)
        print('PASS circuit',k,'16 paths, chosen positions',*ids,flush=True)
    assert sum(total.values())==2368
    print('PASS all 2368 alternatives, by test number',dict(sorted(total.items())))
if __name__=='__main__':run()
