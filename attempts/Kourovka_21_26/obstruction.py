"""Obstructions to *auxiliary* linear strengthenings, not Kourovka 21.26.
First example over F7 with F49=F7[i], i^2=-1. Later examples over F5.
See solution.md §§8, 28 for their precise scope."""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import product
from collections import deque
from functools import cache
from pathlib import Path
import json

def mul(g,h):
    a,b,c,d=g
    e,f,u,v=h
    return ((a*e+b*u)%7,(a*f+b*v)%7,(c*e+d*u)%7,(c*f+d*v)%7)

def act(g,v):
    a,b,c,d=g
    x,y=v
    return ((a*x+b*y)%7,(c*x+d*y)%7)

I=(1,0,0,1)
def closure(*gens):
    elements={I}
    todo=deque([I])
    while todo:
        x=todo.popleft()
        for g in gens:
            y=mul(x,g)
            if y not in elements:
                elements.add(y)
                todo.append(y)
    return elements

def stab(G,v):
    return frozenset(g for g in G if act(g,v)==v)

def main():
    # 2+2i has norm 1 and square i.
    rot=(2,5,2,2)
    bar=(1,0,0,6)
    diag=(1,0,0,2)
    A=closure(rot,bar)
    B=closure(diag)
    assert (len(A),len(B))==(16,3)
    V=set(product(range(7),repeat=2))
    u,w=(1,0),(0,1)
    assert {len(stab(A,x)) for x in V-{(0,0)}}=={2}
    goodA={x for x in V if stab(A,x)<=stab(A,u)}
    goodB={x for x in V if stab(B,x)<=stab(B,w)}
    assert goodA=={(x,0) for x in range(1,7)}
    assert not goodA&goodB
    relaxed={x for x in V if any(stab(A,x)<=stab(A,act(g,u)) for g in A)}
    assert len(relaxed&goodB)==18
    whole=closure(rot,bar,diag)
    assert len(whole)==2016 and len(whole)%7==0
    print('auxiliary example: |A|, |B|, |<A,B>| =',len(A),len(B),len(whole))
    print('exact target successes:',len(goodA&goodB),'up to conjugacy:',len(relaxed&goodB))
    degree_eight()
    large_rank()


@cache
def trees(n):
    if n==1:
        return ((0,),)
    assert n>1 and not n&(n-1)
    part=trees(n//2)
    out=[]
    for a,b in product(part,repeat=2):
        w=tuple(i+n//2 for i in b)
        out.extend((a+w,w+a))
    assert len(set(out))==2**(n-1)
    return tuple(out)


def perm_stab(v):
    return {s for s in trees(len(v)) if all(v[i]==v[j] for i,j in enumerate(s))}


def proper(v,w):
    # v is old support. The test is existence of a strictly smaller
    # stabilizer at support w, allowing arbitrary nonzero entries.
    return (v!=w and all(x<=y for x,y in zip(v,w,strict=True))
            and perm_stab(w)<=perm_stab(v))


def degree_eight():
    z='00011101'
    all_v=[''.join(v) for v in product('01',repeat=8)]
    assert not any(proper(z,w) for w in all_v)
    orbit={''.join(z[j] for j in p) for p in trees(8)}
    assert all(any(w[i:i+2]=='00' for i in range(0,8,2)) for w in orbit)
    # The companion of x^2+x+1 has order 3, no fixed nonzero vector.
    def c(x):
        a,b=x
        return (-b%5,(a-b)%5)
    for x in product(range(5),repeat=2):
        assert c(c(c(x)))==x and (c(x)==x)==(x==(0,0))
    print('degree eight: support orbit',len(orbit),'admissible with no zero pair: 0')


def join(a,b):
    return ''.join(sorted((a,b)))


@cache
def lower(z):
    # Canonical support types allowing a weakly smaller stabilizer.
    if len(z)==1:
        return frozenset((z,'1'))
    k=len(z)//2
    l,r=z[:k],z[k:]
    assert l<=r
    return frozenset(join(a,b) for a,b in product(lower(l),lower(r)) if l==r or a!=b)


@cache
def canonical(s):
    if len(s)==1:
        return s
    k=len(s)//2
    return join(canonical(s[:k]),canonical(s[k:]))


def large_rank():
    # Independently validate the recurrence by testing inclusions of
    # the actual permutation stabilizers on up to eight letters.
    for n in (1,2,4,8):
        all_v=[''.join(v) for v in product('01',repeat=n)]
        for v in sorted(set(map(canonical,all_v))):
            assert lower(v)=={canonical(w) for w in all_v if v==w or proper(v,w)}
    s='0000'
    chain=[]
    for size in range(6,1,-1):
        assert s in lower(s) and len(lower(s))==size
        # Choose an extremal extension, then join a copy as a sibling.
        t=max(lower(s),key=lambda v:(v.count('1'),v))
        assert s!=t and lower(t)=={t}
        chain.append([len(s),s,t,len(lower(s))])
        s=join(s,t)
    assert len(s)==128 and lower(s)=={s}
    assert [i for i in range(0,len(s),4) if s[i:i+4]=='0000']==[0]
    # Independent signs at zero positions, and all permutations preserving
    # the support, give the order of the signed stabilizer.
    def order(v):
        if len(v)==1:
            return 1 if v=='1' else 2
        a,b=v[:len(v)//2],v[len(v)//2:]
        return order(a)*order(b)*(2 if a==b else 1)
    # On the zero four-block the three single-line orbits have stabilizer
    # orders 16,2,1. These give necessary tests using subgroup orders on
    # each coordinate, and the projection to the permutation stabilizer.
    u=(2,1,16,1)
    admissible=[v for v in product((1,2),repeat=4)
                if all(a<=b for a,b in zip(v,u,strict=True))
                and perm_stab(v)<=perm_stab(u)]
    assert not admissible
    data=dict(chain=chain,support=s,signed_stabilizer_order=order(s),
              rank=len(s),degree=2*len(s),nonzero_patterns=16,admissible=admissible)
    Path('obstruction.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print('degree',2*len(s),'fixed quotient minimum, signed stabilizer order',
          order(s),'admissible all-nonzero patterns:',len(admissible))

if __name__=='__main__':
    main()
