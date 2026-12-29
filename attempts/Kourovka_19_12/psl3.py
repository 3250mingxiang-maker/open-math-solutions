"""Exact small fields for the PSL_3 and PSU_3 arguments in solution.md.
Pure Python. No character table or group library required.
"""
from collections import deque
from math import gcd

def verify(q,unitary=False):
    assert q in ((3,4) if unitary else (2,3,4))
    Q=q*q if unitary else q
    # Binary fields use x^2+x+1 or x^4+x+1. F9 uses x^2+1.
    def times(x,y):
        if Q<=3: return (x*y)%Q
        if Q==9:
            a,b=x%3,x//3
            c,d=y%3,y//3
            return (a*c-b*d)%3+3*((a*d+b*c)%3)
        p=0
        while y:
            if y&1: p^=x
            x*=2
            if x>=Q: x^=Q+3
            y//=2
        return p
    def plus(x,y):
        if Q==9: return (x%3+y%3)%3+3*((x//3+y//3)%3)
        return x^y if Q in (4,16) else (x+y)%Q
    F=range(Q)
    add=[[plus(x,y) for y in F] for x in F]
    mul=[[times(x,y) for y in F] for x in F]
    neg=[next(y for y in F if add[x][y]==0) for x in F]
    unit=[0]+[next(y for y in F if mul[x][y]==1) for x in range(1,Q)]
    def canonical(m):
        u=unit[next(x for x in m if x)]
        return tuple(mul[u][x] for x in m)
    def product(a,b):
        r=[]
        for i in (0,3,6):
            x,y,z=mul[a[i]],mul[a[i+1]],mul[a[i+2]]
            for j in (0,1,2):
                r.append(add[add[x[b[j]]][y[b[3+j]]]][z[b[6+j]]])
        return canonical(r)
    ident=(1,0,0,0,1,0,0,0,1)
    def tr(i,x):
        a=list(ident)
        a[i]=x
        return tuple(a)
    if not unitary:
        gens=[(tr(i,x),tr(i,neg[x])) for i in (1,5,6) for x in ([1,2] if q==4 else [1])]
    else:
        # Hermitian form with ones on the anti-diagonal. Generators are
        # -J and upper unitriangular matrices satisfying b+b^q=-a^(q+1).
        minus=neg[1]
        w=(0,0,minus,0,minus,0,minus,0,0)
        gens=[(w,w)]
        bar=[times(times(a,a),a) if q==3 else times(times(a,a),times(a,a)) for a in F]
        for a in ([1,3] if q==3 else [1,2,4,8]):
            b=next(x for x in F if add[x][bar[x]]==neg[mul[a][bar[a]]])
            g=(1,a,b,0,1,neg[bar[a]],0,0,1)
            h=(1,neg[a],bar[b],0,1,bar[a],0,0,1)
            gens.append((g,h))
        for g,h in gens:
            assert tuple(bar[g[(2-j)*3+2-i]] for i in range(3) for j in range(3))==h
    assert all(product(a,b)==ident for a,b in gens)
    # All generators have determinant one. Equality with the known group
    # order proves completeness, even without using elementary generation.
    G={ident}
    todo=deque([ident])
    while todo:
        a=todo.popleft()
        for b,_ in gens:
            c=product(a,b)
            if c not in G:
                G.add(c); todo.append(c)
    e=-1 if unitary else 1
    assert len(G)==q**3*(q**3-e)*(q**2-1)//gcd(q-e,3)
    idx={}
    reps=[]
    for a in sorted(G):
        if a in idx: continue
        k=len(reps)
        reps.append(a)
        idx[a]=k
        todo.append(a)
        while todo:
            x=todo.popleft()
            for g,h in gens:
                y=product(product(g,x),h)
                assert y in G
                if y not in idx:
                    idx[y]=k; todo.append(y)
                else: assert idx[y]==k
    assert len(idx)==len(G)
    K=len(reps)
    # Fix one element of each multiplier and move the left factor over G.
    # These are precisely the supports of all class products at that target.
    matchings=[]
    for c in reps:
        adj=[{} for _ in reps]
        for a in G:
            adj[idx[a]][idx[product(a,c)]]=a
        rev={}
        def augment(i,seen):
            if i in seen: return False
            seen.add(i)
            for j in sorted(adj[i]):
                if j not in rev or augment(rev[j],seen):
                    rev[j]=i
                    return True
            return False
        for i in range(K):
            assert augment(i,set())
        assert sorted(rev)==sorted(rev.values())==list(range(K))
        for j,i in rev.items():
            a=adj[i][j]
            assert idx[a]==i and idx[product(a,c)]==j
        matchings.append(rev)
    typ="PSU" if unitary else "PSL"
    print(f'{typ}(3,{q})  order {len(G)}  classes {K}  perfect matchings {len(matchings)}')

def count_check(q,e):
    # Exact class counts for q >= 5. The formula is valid for prime powers.
    v=q-e
    d=gcd(3,v); h=v//d
    r=(q*q+e*q+1-d)//(3*d)
    a=(q*q-1-v)//(2*d)
    # Unordered triples of distinct exponents in Z/(q-1), sum zero.
    # Subtract the union of the three diagonals, then apply Burnside.
    distinct=(v**2-3*v+2*d)//6
    split3=(distinct+d-1)//d
    assert a>=h and r>=h and r>=2
    assert e==1 or split3>=2
    return h,d,split3,a,r

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for q in [2,3,4]:
        verify(q)
    for q in [3,4]:
        verify(q,True)
    for e in (1,-1):
        for q in (5,7,8,9,11,13,16,25,27,31,37,49,64,81,121):
            print('L' if e==1 else 'U','q h d n6 n7 n8',q,*count_check(q,e))
