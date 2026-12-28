"""Bounds for semilinear permutations of lines, solution.md §35."""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from collections import Counter
import json


def factors(n):
    result={}
    t=2
    while t*t<=n:
        while n%t==0:
            result[t]=result.get(t,1)*t
            n//=t
        t+=1
    if n>1:
        result[n]=n
    return result


def local(r,f):
    q=r**f
    t=factors(f)
    a=factors(q-1)
    s=t.pop(2,1)
    m=a.pop(2)
    t.pop(r,None)
    k=(q-1)//m
    if s==1:
        inactive=0
    else:
        u=isqrt(q)
        assert u*u==q
        inactive=(u-1)//factors(u-1)[2]
    assert (k-inactive)%s==0
    L=(k-inactive)//s
    odd=len(a)+sum((p if p in a else 1)*r**(f//p) for p in t)
    largest=max([1]+[a.get(p,1)*t.get(p,1) for p in set(a)|set(t)])
    assert largest*m<=q-1 or largest<=f
    lower=L-(2*odd+largest-1)//(m*s)
    return [r,f,q,m,s,L,odd,largest,lower]


def square49():
    """Direct action on discrete exponents 0..47, and the field zero 48."""
    G=[tuple((h*j+3*i)%48 for j in range(48))+(48,)
       for h in (1,7) for i in range(16)]
    assert G[0]==tuple(range(49)) and len(set(G))==32
    mult=[[G.index(tuple(g[i] for i in h)) for h in G] for g in G]
    def extend(H,a):
        old=set(H)
        todo=[a]
        while todo:
            t=todo.pop()
            if t not in old:
                old.add(t)
                todo.extend(mult[t][h] for h in old)
                todo.extend(mult[h][t] for h in old)
        return frozenset(old)
    subs=set()
    stack=[frozenset({0})]
    while stack:
        H=stack.pop()
        if H in subs:
            continue
        subs.add(H)
        stack.extend(extend(H,a) for a in range(32) if a not in H)
    hist=Counter()
    axes=Counter()
    for H in subs:
        assert all(mult[a][b] in H for a in H for b in H)
        st=[{a for a in H if G[a][j]==j} for j in range(49)]
        axes[sum(len(st[i])>1 for i in range(8))]+=1
        for v in range(49):
            for c in range(3):
                good=sum(any(st[j]<=st[G[a][v]] for a in H) for j in range(c,48,3))
                assert good>=8
                hist[good]+=1
    return dict(subgroups=len(subs),axes=sorted(axes.items()),good=sorted(hist.items()))


def main():
    high=243**2
    rows=[]
    for r in range(3,243,2):
        if len(factors(r))!=1 or r not in factors(r):
            continue
        f=2
        while r**f<high:
            rows.append(local(r,f))
            f+=1
    rows.sort(key=lambda v:v[2])
    exc=[v[2] for v in rows if v[-1]<3]
    assert exc==[9,25,49,81,961,16129]
    assert high>=38**3 and high>=15**4
    odd=F(2,38)+F(2,38**2)
    low=(F(2,3)*(1-F(1,high))-odd-F(1,8)-F(6,15)*(1+F(1,243)))
    lowodd=1-F(1,high)-odd-F(1,2)-F(3,38**2)
    assert low>0 and lowodd>0
    result=dict(rows=rows,exceptions=exc,even_tail=str(low),odd_tail=str(lowodd),
                square49=square49())
    print("Extension fields",len(rows),"exceptions to counting",exc,"tail slacks",low,lowodd)
    print("49-element field",result["square49"])
    Path("semilinear_bounds.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
