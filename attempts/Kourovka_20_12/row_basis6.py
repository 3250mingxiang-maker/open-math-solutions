"""Coordinates on the three marked rows, plus their spare row."""
from check_forks import F,tagged,clean,inv,D,T
from table_checks import catalogue
from itertools import product
K=range(4)
FOUR=(4,4,4)
def row_basis(i):
    assert i in (30,33,35,94)
    X,Y=catalogue(FOUR)[i]
    C=[b'',bytes([F-1]),bytes([F-2]),bytes([F-5])]
    E=tagged(T,Y)
    B={0:b''}
    for _ in range(3):
        u,j,v,k=next((u,j,v,k) for e in E for (u,j),(v,k) in (e,e[::-1]) if j in B and k not in B)
        B[k]=clean(B[j]+C[u]+inv(C[v]))
    B=[B[h] for h in K]
    assert all(clean(B[j]+C[u])==clean(B[k]+C[v]) for (u,j),(v,k) in E)
    A=[b'',None,bytes([F+4]),None]
    for (u,j),(v,k) in tagged(D,X):A[v]=clean(A[u]+B[j]+inv(B[k]))
    return A,B,C
def reject(w,i):
    # If the only active suffixes are the three displayed ones, a true
    # relation on the four row colours must pass at every junction.
    if not w or any(abs(x-F) not in (1,2,5) for x in w):return False
    X,Y=catalogue(FOUR)[i]; E=tagged(T,Y)
    s=[]
    for x in w:
        r={1:1,2:2,5:3}[abs(x-F)]
        for a in ((r,0) if x>F else (0,r)):
            if s and s[-1]==a:s.pop()
            else:s.append(a)
    while len(s)>1 and s[0]==s[-1]:
        # Cancel across the base point, keeping positive steps first.
        s=s[1:-1]
        if s:s=s[1:]+s[:1]
    if not s:return False
    n=len(s)//2
    assert 2*n==len(s)
    bycell={c:t for t,e in enumerate(E) for c in e}
    ok=[{a for a in K if ''.join(X)[a] not in label} for label in Y]
    possible=set()
    for start in product(range(n),range(3)):
        seen=set();targets=set(K);todo=[start]
        while todo and targets:
            j,q=todo.pop()
            if q is None:targets.clear();break
            if (j,q) in seen:continue
            seen.add((j,q));targets&=ok[q]
            for r,k in E[q]:
                if r==s[2*j]:
                    todo.append(((j+1)%n,bycell.get((s[2*j+1],k))))
                if r==s[2*j-1]:
                    todo.append(((j-1)%n,bycell.get((s[2*j-2],k))))
        if targets:
            possible.update(set(range(n))-{j for j,q in seen if s[2*j] in {a for a,b in E[q]}})
        if len(possible)==n:return False
    return True

