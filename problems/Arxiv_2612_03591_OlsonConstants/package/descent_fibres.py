"""Elementary restrictions on the rows of a lifted set.

All inputs are counts. Sumset support is bounded by Kneser's theorem in
the appropriate kernel. Prime cyclic restricted sums use Restricted.lean.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(None)
def add(h,x,y):
    if not x or not y:
        return 0
    if x+y>h:
        return h
    return min(((x-1)//d+(y-1)//d+1)*d for d in range(1,h+1) if h%d==0)


@lru_cache(200000)
def extend(h,A,B):
    x,a=A
    y,b=B
    t=min(x,y)
    p=add(h,x,y)
    q=max(add(h,a,y),add(h,x,b))
    if x+y>=h+2:
        q=h
    elif t>=2:
        q=max(q,(x*y-h+t-2)//(t-1))
    return p,q


def merge(h,A,B):
    x,a=A
    y,b=B
    return max(x,y),max(a,b,x+y-h)


def base(h,n,k):
    k=min(k,n-k)
    if k==0:
        return 1,0
    s=n-int(k==2 and n&(n-1)==0 and h%n==0)
    if k>=2:
        m=n-k+2
        p=2*m-h-(h & -h)
        if k>=3 and h%2==0 and 2*m+2>h:
            p=2*m-h
        if p>=1:s=h
        if p>=3:return h,h
    return s,0


def via_fibres(h,p,mixed=False):
    m=h//p
    small=table(m)
    result=[[(h,h)]*(n+1) for n in range(h+1)]
    for sizes in combinations_with_replacement(range(m+1),p):
        if mixed and sizes[-2]==0:
            continue
        n=sum(sizes)
        test=[[(0,0)]*p for _ in range(n+1)]
        a,b=sizes[:2]
        for r,A in enumerate(small[a]):
            for s,B in enumerate(small[b]):
                u=extend(m,A,B)
                if p==2:
                    dest=test[r+s]
                    dest[s%2]=merge(m,dest[s%2],u)
                else:
                    assert p==3
                    for t,C in enumerate(small[sizes[2]]):
                        dest=test[r+s+t]
                        j=(s+2*t)%3
                        if dest[j][1]<m:
                            dest[j]=merge(m,dest[j],extend(m,u,C))
        for k,values in enumerate(test):
            z=sum(x for x,b in values)
            d=sum(b for x,b in values)
            x,b=result[n][k]
            result[n][k]=min(z,x),min(d,b)
    return result


@lru_cache(None)
def table(h):
    prime=h>=2 and not any(h%d==0 for d in range(2,h))
    cases=[]
    for p in (2,3):
        if not prime and h%p==0 and h<=(50 if p==2 else 36):
            cases.append(via_fibres(h,p))
    vals=[]
    for n in range(h+1):
        out=[]
        for k in range(n+1):
            a,b=base(h,n,k)
            if prime:
                a=max(a,min(h,k*(n-k)+1))
            for t in cases:
                s,d=t[n][k]
                a=max(s,a)
                b=max(b,d)
            if 0<k<n:
                U,V=vals[n-1][k],vals[n-1][k-1]
                r,z=merge(h,U,V)
                a=max(a,r)
                b=max(b,z,h-n*(h-U[0])//k,h-n*(h-V[0])//(n-k))
            assert 0<=b<=a<=h
            out.append((a,b))
        vals.append(tuple(out))
    return tuple(vals)



@lru_cache(None)
def balanced(h,p):
    return via_fibres(h,p,True)



@lru_cache(None)
def four_cells(m,n,split):
    """Minimum supports for rows occupying a generating pattern in a
    quotient of order four. split distinguishes the Klein group."""
    H=4*m
    answer=[(H,H)]*(n+1)
    for a in range(n//4+1):
        for b in range(a,min(m,n-a)+1):
            for d in range(b,min(m,n-a-b)+1):
                c=n-a-b-d
                if c<a or c>m or (split and not b<=c<=d):
                    continue
                if (split and b==0) or (not split and min(a+c,b+d)==0):
                    continue
                # In this cyclic ordering c,d are adjacent. In the
                # split case we require at least three nonempty cells.
                sizes=(a,b,c,d)
                profiles={(0,0):(1,0)}
                for position,count in enumerate(sizes):
                    if not count:
                        continue
                    out={}
                    for (k,j),u in profiles.items():
                        for r,v in enumerate(table(m)[count]):
                            y=(j^(position*(r%2))) if split else (j+position*r)%4
                            index=k+r,y
                            new=extend(m,u,v)
                            out[index]=merge(m,out.get(index,(0,0)),new)
                    profiles=out
                for k in range(n+1):
                    layer=[profiles.get((k,j),(0,0)) for j in range(4)]
                    s,t=answer[k]
                    answer[k]=min(s,sum(i for i,j in layer)),min(t,sum(j for i,j in layer))
    return answer


@lru_cache(20000)
def normalized(h,n,g,a):
    """One positive level generating with the height-zero terms."""
    result=[extend(h,v,(g,0)) for v in table(h)[n]]
    for p,bound in ((2,50),(3,36)):
        if h%p or h>bound:
            continue
        m=h//p
        if m<n:
            continue
        mix=balanced(h,p)[n]
        plain=table(m)[n]
        for k,((x,y),u,v) in enumerate(zip(result,mix,plain)):
            s,t=extend(h,u,(g,0))
            if a:
                s=min(s,2*v[0])
                t=min(t,2*v[1])
            result[k]=max(x,s),max(y,t)
    if h%4==0 and h<=48 and n<=h//2 and n>=3:
        cyc=four_cells(h//4,n,False)
        klein=four_cells(h//4,n,True)
        for k,((x,y),u,v) in enumerate(zip(result,cyc,klein)):
            s,t=extend(h,(min(u[0],v[0]),min(u[1],v[1])),(g,0))
            if a:
                left,right=table(h//2)[n][k]
                s=min(s,2*left)
                t=min(t,2*right)
            result[k]=max(x,s),max(y,t)
    return tuple(result)


if __name__=='__main__':
    for h,n in [(27,15),(27,14),(18,10),(18,11),(18,12),(12,8),
                (12,9),(40,20),(36,14),(36,21),(21,11),(24,13)]:
        print(h,n,table(h)[n][:n//2+1],flush=True)
