"""Symbolic check of the face mean and independent construction of hitting rows.
Only lookup identities and equalities of ordered site lists are used. No
test pattern, global code, optimization or floating-point comparison is used.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from faces import F,G,Q,values,translated,D0
from brick import clauses,rotate
if not __debug__:raise SystemExit("keep Python assertions enabled")

def clean(L):
    # Subtract one even translation. Equivalent lists have the same first
    # point (0,0) or (0,1) and all the same relative coordinates.
    x,y=L[0]
    return tuple((a-x,b-y+(x+y)%2)for a,b in L)
def add(counter,L,w,flip):
    a,b=clean(L),clean([L[i] for i in flip])
    assert a!=b
    counter[min(a,b)]+=w if a<b else -w

def independent(S):
    # Generate the symmetric closure from the oriented graph relation.
    def cube(x,y,d):return product(range(x-d,x+d+1),range(y-d,y+d+1))
    def rel(a,b):
        x,y=a;i,j=b
        return (y==j and i==x+1)or(i==x and j==y+1 and (x+y)%2==0)
    def N(a):
        B={b for b in cube(*a,1) if b==a or rel(a,b) or rel(b,a)}
        assert len(B)==4
        return B
    vertices=set(S)
    pool=set().union(*(set(cube(*p,1)) for p in S))
    rows=set()
    for a in pool:
        B=N(a)
        def take(X):
            assert X
            if X<=vertices:rows.add(sum(1<<S.index(v)for v in X))
        take(B)
        for b in cube(*a,2):
            if a!=b:
                C=N(b)
                if B&C:take(B^C)
    assert sorted(rows)==clauses(S)
    return len(rows)

def main():
    assert (independent(Q),independent(G))==(42,156)
    base,gain,specs,R,P,RR=values()
    assert len(specs)==2 and len(R)==8192 and len(P)==65536
    J=[(x,y)for x,y in Q if (x+1,y+1)in Q]
    flip=[J.index((1-x,-y))for x,y in J]
    # Check the actual array, including defaults, on all 16-bit words.
    for w in range(65536):
        t=sum((w>>a&1)<<i for i,a in enumerate(flip))
        assert int(P[w])+int(P[t])==0
    rc=Counter();pc=Counter();m=Counter()
    for face,terms in specs:
        assert len(terms)==24
        for i in face:m[sum(Q[i])%2]+=1
        for c,indices in terms:
            L=[Q[i]for i in indices]
            if len(L)==13:rc[clean(L)]+=c
            else:
                assert len(L)==16
                add(pc,L,c,flip)
    assert not any(rc.values()) and not any(pc.values()) and m=={0:6,1:6}
    # A price on a rotated word reads the inverse-rotated ordered list.
    # The two edge reflections of check_star give the minus sign under
    # the involution (x,y) -> (4-x,1-y).
    K=[(x,y) for x,y in G if (x-2,y)in G]
    inv=[K.index((4-x,1-y)) for x,y in K]
    kc=Counter();sites=K
    for j in range(6):
        add(kc,sites,1,inv)
        for _ in range(5):sites=list(map(rotate,sites))
    assert sites==K and not any(kc.values())
    assert all((x+y)%2==0 and translated(Q,(x,y))==sorted(translated(Q,(x,y))) for x,y in D0)
    assert len(D0)==7 and 7*2*base==-917809200*Fraction(18,43)
    assert 7*gain*(m[0]+m[1])==917809200
    print('PASS physical rows',len(RR),len(clauses(G)),'all 65536 antisymmetry comparisons')
    print('zero coefficient classes for rule, phi, price',len(rc),len(pc),len(kc))
    print('selected incidences by parity',m[0],m[1])
    print('PASS symbolic score mean 917809200 * (d - 18/43)')
if __name__=='__main__':main()
