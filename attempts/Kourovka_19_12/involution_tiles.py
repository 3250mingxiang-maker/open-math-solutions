"""Finite certificates for all involution multipliers in alternating groups.
The default command verifies the stored witnesses without any search.
Use --generate to reconstruct them deterministically, then verify.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json, sys

DATA = Path(__file__).with_name("tiles.json")
E = (1,1,1,5)
P = (1,1,2,4)
B = (3,3,3)
Q = (1,1,7)

def valid(t):
    return sum(t)%4==0 and len(t)%2==0

def subsets(t):
    for counts in product(*(range(t.count(i)+1) for i in range(1,7))):
        yield tuple(v for v,j in enumerate(counts,1) for _ in range(j))

def minus(t,x):
    return tuple(sorted((Counter(t)-Counter(x)).elements()))

def minimal(t):
    return not any(p and p!=t and valid(p) for p in subsets(t))

def cases():
    # In a minimal valid block the multiplicity of a 3 or 5 is at most
    # four, and a 4 or 6 at most two. Four or two already make a block.
    box=(1,)*3+(2,)+(3,)*4+(4,)*2+(5,)*4+(6,)*2
    atoms=[t for t in subsets(box) if t and valid(t) and minimal(t)]
    assert E in atoms and P in atoms
    remainders=[t for t in subsets(box) if t and (sum(t)-len(t))%2==0
                and not any(x and valid(x) for x in subsets(t))]
    assert len(atoms)==18 and len(remainders)==20 and B in remainders
    more=[(1,1,1,2,5,6)]
    # With one remaining 2, combine E with the atom containing it.
    # With no remaining 2, use the E-P exchange or the 9-cycle tile.
    def tileable(t):
        if not t: return True
        if t in more or t in remainders and t!=B: return True
        return any(a!=E and not (Counter(a)-Counter(t)) and tileable(minus(t,a)) for a in atoms)
    for a in atoms:
        if 1 not in a and 2 in a: assert tileable(tuple(sorted(E+a)))
        if 1 in a: assert tileable(tuple(sorted(B+a)))
    for r in remainders:
        if 1 not in r: assert tileable(tuple(sorted(E+r)))
    ts=atoms+remainders+more+[(1,1,1,9),(3,3,7)]
    base=[(t,t,j) for t in ts for j in range(1,sum(t)//4+1)
          if t not in (B,E) or j<sum(t)//4]
    return base+[(E,P,2),(B,Q,2)]

def standard(t):
    cycles=[]
    n=0
    for k in t:
        cycles.append(list(range(n,n+k)))
        n+=k
    return cycles

def permutation(cycles):
    a=[-1]*sum(map(len,cycles))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            a[i]=j
    return a

def cycles(g):
    used=[False]*len(g)
    out=[]
    for i in range(len(g)):
        if not used[i]:
            a=[]
            while not used[i]:
                used[i]=True
                a.append(i)
                i=g[i]
            out.append(a)
    return out

def intersections(A,B):
    # Require an intersection for every matched pair of cycles to be padded.
    A=[set(a) for a in A if len(a)>=3]
    B=[set(b) for b in B if len(b)>=3]
    def visit(i,taken):
        if i==len(A): return []
        for j,b in enumerate(B):
            if j not in taken and len(A[i])==len(b) and A[i]&b:
                r=visit(i+1,taken|{j})
                if r is not None: return [min(A[i]&b)]+r
        return None
    return visit(0,set())

def find(t,s,jj,rng):
    A=standard(t)
    a=permutation(A)
    n=sum(t)
    d=list(range(n))
    for rep in range(1,150001):
        p=list(range(n))
        rng.shuffle(d)
        for i,j in zip(d[:4*jj:2],d[1:4*jj:2]):
            p[i]=j; p[j]=i
        b=[a[i] for i in p]
        B=cycles(b)
        if tuple(sorted(map(len,B)))==s and (t!=s or intersections(A,B) is not None):
            print(t,s,rep,flush=True)
            return p
    raise ValueError((t,s,jj))

def verify(t,s,jj,p):
    n=sum(t)
    assert n==sum(s) and (n-len(t))%2==0 and (n-len(s))%2==0
    assert sorted(p)==list(range(n))
    assert all(p[p[i]]==i for i in range(n))
    assert sum(p[i]!=i for i in range(n))==4*jj
    A=standard(t)
    a=permutation(A)
    b=[a[i] for i in p]
    B=cycles(b)
    assert tuple(sorted(map(len,B)))==s
    if t==s:
        cuts=intersections(A,B)
        assert cuts is not None
        # Test one independent four-letter extension of each long cycle.
        for z in cuts:
            prev=a.index(z)
            m=len(p)
            a[prev]=m
            a.extend([m+1,m+2,m+3,z])
            p.extend([m+2,m+3,m,m+1])
        ext=sorted(k+4 if k>=3 else k for k in t)
        assert sorted(map(len,cycles(a)))==ext
        assert sorted(map(len,cycles([a[i] for i in p])))==ext

def main():
    if not __debug__: raise RuntimeError("Enable assertions")
    blocks=cases()
    if '--generate' in sys.argv:
        rng=Random(1912)
        rows=[dict(x=t,y=s,j=j,involution=find(t,s,j,rng)) for t,s,j in blocks]
        DATA.write_text(json.dumps(rows,indent=1)+'\n',encoding='utf-8')
    rows=json.loads(DATA.read_text(encoding='utf-8'))
    assert len(rows)==len(blocks)
    for (t,s,j),r in zip(blocks,rows):
        assert (tuple(r['x']),tuple(r['y']),r['j'])==(t,s,j)
        verify(t,s,j,r['involution'].copy())
    print("Verified",len(rows),"tiles, including the two exceptional pairs and long-cycle extensions.")

if __name__=='__main__': main()
