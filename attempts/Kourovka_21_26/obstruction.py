"""Counterexample to an *auxiliary* linear strengthening, not Kourovka 21.26.
All matrices and vectors are over F7. Use F49=F7[i], i^2=-1."""
from itertools import product
from collections import deque
from math import prod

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
    assert __debug__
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
    assert len(relaxed&goodB)>0
    whole=closure(rot,bar,diag)
    assert len(whole)%7==0
    print('auxiliary example: |A|, |B|, |<A,B>| =',len(A),len(B),len(whole))
    print('exact target successes:',len(goodA&goodB),'up to conjugacy:',len(relaxed&goodB))

if __name__=='__main__':
    main()
