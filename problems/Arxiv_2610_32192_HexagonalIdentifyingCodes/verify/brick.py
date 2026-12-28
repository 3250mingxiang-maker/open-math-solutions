"""Physical coordinates, rigid symmetries and exact local identifying-code constraints."""
moves=[(-1,-1),(1,-1),(2,0),(1,1),(-1,1),(-2,0)]

def nb(v):
    x,y=v
    return {v,(x-1,y),(x+1,y),(x,y+1-2*((x+y)%2))}

def clauses(S):
    # Any row contained in S has a vertex in S in one of the closed
    # neighborhoods. Thus at least one possible center lies in N[S].
    R=set()
    for v in set.union(*(nb(x) for x in S)):
        B=nb(v)
        for A in [B]+[B^nb(u) for u in set.union(*(nb(x) for x in B))-{v}]:
            if A.issubset(S):
                assert A
                R.add(sum(1<<S.index(x) for x in A))
    return sorted(R)

def rotate(v):
    # 60 degrees about the centre of the face with bottom left corner (0,0).
    x,y=v
    X,Y=2*x-2,6*y+(-1)**((x+y)%2)-3
    a,b=(X-Y)//2,(3*X+Y)//2
    assert a%2==0
    xx=a//2+1
    for sign in [1,-1]:
        if (b+3-sign)%6:continue
        yy=(b+3-sign)//6
        if (-1)**((xx+yy)%2)==sign:return xx,yy
    raise ValueError(v)

def d6(S):
    P=[]
    for rev in (False,True):
        V=[(2-x,y) if rev else (x,y) for x,y in S]
        for i in range(6):
            P.append([S.index(v)for v in V])
            V=list(map(rotate,V))
    assert len({tuple(p) for p in P})==12
    return P

def fast54(p):
    assert len(p)==54
    masks=[]
    for m in range(0,54,9):
        block=[0]
        for j in p[m:m+9]:
            x=1<<j if j>=0 else 0
            block+= [w|x for w in block]
        masks.append(block)
    a,b,c,d,e,f=masks
    return lambda w:a[w&511]|b[w>>9&511]|c[w>>18&511]|d[w>>27&511]|e[w>>36&511]|f[w>>45]
