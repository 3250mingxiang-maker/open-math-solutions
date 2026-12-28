"""All four splits of the selected edges into two paths, in each circuit.

Word identities are used only as necessary conditions. The two-way
normalizations rely on torsion-freeness and the fixed circuit equation.
For a pair clash only a one-way consequence is used.
"""
if not __debug__:raise RuntimeError('assertions required')
import json
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from five_paths import GRIDS,A,reason
from verify_cycle import inv,amenable,reduce_rel,variants as rotations
from audit_five import parse
variants=lru_cache(30000)(rotations)

@lru_cache(None)
def shrink(w,r):
    while len(w)>3:
        found=False
        for q in variants(r):
            for v in (w[i:]+w[:i] for i in range(len(w))):
                if q[:4]==v[:4]:
                    w=reduce_rel(inv(q[4:])+v[4:])
                    found=True;break
            if found:break
        if not found:break
    return w
def red(w):
    t=[]
    for i in w:
        if t and t[-1]==-i:t.pop()
        else:t.append(i)
    return tuple(t)
def setup(k):
    B=GRIDS[k]
    es=parse(json.loads(Path(__file__).with_name('five-grids.json').read_bytes())[k][0])
    r,={reduce_rel(A[i]+B[s]+inv(A[j]+B[t])) for (i,s),(j,t) in es}-{()}
    U=set(product(range(3),range(5)))-set(sum(es,()))
    paths=[inv(B[b])+B[d] for i in (1,2) for b,d in [sorted(z for j,z in U if j==i)]]
    P=[red(a+b) for a,b in product(A,B)]
    assert len(r)==6 and len(paths)==2 and len(P)==15
    return r,paths,P
def shape(k):
    r,steps,P=setup(k)
    for types in [(1212,0),(121,2),(212,1),(12,12)]:
        for signs in product((1,-1),repeat=4):
            it=iter(signs)
            def walk(t):
                c=[()]
                if t:
                    for i in str(t):
                        w=steps[int(i)-1];c.append(red((w if next(it)>0 else inv(w))+c[-1]))
                return c
            left,right=map(walk,types)
            yield types,signs,left,right
@lru_cache(None)
def short(w,r):
    # Relator normalization using substitutions from r. May use cyclic rotations
    # and roots of proper powers because the equation is w=1.
    if len(w)<3:return w
    known={w}
    for z in range(2):
        new=set()
        for a in known:
            if len(a)>len(w):continue
            for i in range(len(a)):
                b=a[i:]+a[:i]
                for q in variants(r):
                    if q[:3]==b[:3]:new.add(shrink(reduce_rel(inv(q[3:])+b[3:]),r))
        known.update(new)
    return min(known,key=lambda v:(len(v),v))
@lru_cache(None)
def weak(w,r):
    return w and len(w)<=12 and reason(w,r)!=None
@lru_cache(None)
def clash(u,v,r):
    if not u or not v or u==v:return False
    for a,b in product(variants(u),variants(v)):
        if a[:2]!=b[:2]:continue
        z=short(shrink(reduce_rel(inv(a)+b),r),r)
        if z and len(z)<=8 and amenable(z):return True
    return False
def verify(k):
    r,steps,P=setup(k)
    def rel(p,q):return short(shrink(reduce_rel(p+inv(q)),r),r)
    def terms(c):return [red(p+t) for t in c for p in P]
    def candidates(V):
        L=[]
        for i,p in enumerate(V):
            diff={rel(p,q) for j,q in enumerate(V) if i!=j}
            if () in diff:continue
            L.append((max(map(len,diff)),sum(map(len,diff)),i,diff))
        return sorted(L)
    counts=Counter()
    def test(c):
        assert len(c)==6
        neg={rel(p,q) for p,q in combinations(c,2)}
        if () in neg:return 'identical'
        lines=[]
        for _,_,i,D in candidates(terms(c)):
            D={w for w in D if w not in neg and not weak(w,r)}
            if not D:return 'direct'
            lines.append((len(D),i,D))
        lines.sort()
        for n,i,Q in lines:
            if all(any(all(clash(u,v,r) for v in S) for m,j,S in lines if i!=j) for u in Q):return 'pair'
        return None
    for ty,s,lc,rc in shape(k):
        a=terms(lc);b=terms(rc); flip=False
        i=next((i for _,_,i,D in candidates(a) if all(weak(w,r) for w in D)),None)
        if i==None:
            a,b,lc,rc=b,a,rc,lc;flip=True
            i=next((i for _,_,i,D in candidates(a) if all(weak(w,r) for w in D)),None)
        assert i!=None
        # At the pivot the mate must be in the second path. Its
        # untranslated value q forces the relative translate q^-1 a[i].
        for q in sorted(set(b)):
            cc=lc+[red(d+inv(q)+a[i]) for d in rc]
            kind=test(cc)
            assert kind, (k,ty,s,i,q,cc)
            counts[kind]+=1
        print('PASS',k,*ty,''.join('+' if t>0 else '-' for t in s),'swap',int(flip),'pivot',i,'branches',len(set(b)),flush=True)
    print('PASS circuit',k,'translations',sum(counts.values()),dict(sorted(counts.items())),flush=True)
    return sum(counts.values())

if __name__=='__main__':
    assert set(GRIDS)=={57,91}
    counts=[verify(k) for k in GRIDS]
    print('PASS all 128 signed splits and',sum(counts),'translations')
