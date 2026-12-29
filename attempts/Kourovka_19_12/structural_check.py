"""Exact low-degree cross-checks for the three alternating-group constructions."""
from collections import Counter
from class_math import ClassMath, split
from explore import label, representative
from involution_tiles import E,P,B,Q

def change(t,a,b):
    v=Counter(t)
    assert not Counter(a)-v
    return tuple(sorted((v-Counter(a)+Counter(b)).elements(),reverse=True))

def inv_partner(t,k):
    # Target has 2k transpositions. Remove the two kinds of spare 4-block.
    n=sum(t)
    f,r=t.count(1),t.count(2)
    i,a=divmod(f,4)
    h,b=divmod(r,2)
    u=tuple(x for x in t if x>2)+(2,)*b+(1,)*a
    m=sum(u)
    s=m//4
    if k>=s:
        if m%4==0:
            if a==3 and b==0 and 5 in u:
                u=change(u,E,P)
            elif a==2 and b==1 and 4 in u:
                u=change(u,P,E)
        if m%4==1:
            if a==0 and u.count(3)>=3:
                u=change(u,B,Q)
            elif a==2 and 7 in u:
                u=change(u,Q,B)
    N=i+h
    rem=max(0,k-s)
    new_i=i if i<N-rem else 2*N-rem-i
    y=tuple(sorted(u+(1,)*(4*new_i)+(2,)*(2*(N-new_i)),reverse=True))
    assert sum(y)==n
    return y

def triple_partner(t,k):
    n=sum(t)
    i,a=divmod(t.count(1),3)
    N=i+t.count(3)
    u=tuple(d for d in t if d not in (1,3))+(1,)*a
    m=sum(u)
    s=m//3
    if m==4 and k==N+1:
        assert u==(2,2) and N>=1
        ii=0 if i==0 else N+1-i
    else:
        j=0 if m==4 else min(k,s)
        r=k-j
        ii=i if i<N-r else 2*N-r-i
        if m>=8 and m%4==0 and j%2:
            b=m//2
            d=10 if j>2*(b//3) else 6
            v=(d,)+(2,)*(b-d//2)
            w=(2,)*b
            if u==v: u=w
            elif u==w: u=v
    y=tuple(sorted(u+(1,)*(3*ii)+(3,)*(N-ii),reverse=True))
    assert sum(y)==n
    return y

def exceptional_fpf(n,k):
    # c=(1,...,k) in one-based notation. Build the FPF involution x.
    assert n%4==0 and n>k
    h=(k-1)//2
    if n==k+1:
        pairs=[(0,2),(1,4),(3,5)]
        for i in range(6,2*h,4):
            pairs.extend([(i,i+2),(i+1,i+3)])
    else:
        pairs=[(i,i+h) for i in range(h)]
    pairs.extend((i,i+1) for i in range(2*h,n,2))
    x=[-1]*n
    for i,j in pairs:
        x[i]=j; x[j]=i
    assert all(i!=v and v>=0 and x[v]==i for i,v in enumerate(x))
    c=representative(((k,)+(1,)*(n-k),0))
    y,s=label(tuple(x[v] for v in c))
    assert s==0 and n-y.count(1)>k and y[0]>2
    return y

def single_swaps(n,k,types):
    h=(k-1)//2
    swaps={}
    for t in types:
        r=n-len(t)
        if r>=h: continue
        if not r:
            y=(k,)+(1,)*(n-k)
        else:
            p=[i-1 for i in t if i>1]
            p[0]+=2*h-2*r
            y=tuple(i+1 for i in p)+(1,)*(r+1-len(p)+n-k)
            assert not split(y) and n-len(y)==2*h-r
        assert t not in swaps and y not in swaps
        swaps[t]=y
        swaps[y]=t
    if n%4==0:
        t=(2,)*(n//2)
        y=exceptional_fpf(n,k)
        assert t not in swaps and y not in swaps
        swaps[t]=y; swaps[y]=t
    return swaps

def same_type_supported(M,c,t):
    ids=[i for i,(u,s) in enumerate(M.L) if u==t]
    return all(M.entry(i,i,c)>0 for i in ids) or (
        len(ids)==2 and M.entry(ids[0],ids[1],c)>0)

def verify(M):
    n=M.n
    L=M.L
    ids={l:i for i,l in enumerate(L)}
    cnt=[0,0,0,0]
    for k in range(1,n//3+1):
        c=ids[((3,)*k+(1,)*(n-3*k),0)]
        for t in M.types:
            y=triple_partner(t,k)
            assert triple_partner(y,k)==t
            if t==y: assert same_type_supported(M,c,t)
            elif split(t) or split(y):
                x,z=(t,y) if split(t) else (y,t)
                assert not split(z) and same_type_supported(M,c,x)
                assert all(M.entry(ids[x,e],ids[z,0],c)>0 for e in (1,-1))
            else: assert M.entry(ids[t,0],ids[y,0],c)>0
            cnt[3]+=1
    for k in range(1,n//4+1):
        c=ids[((2,)*(2*k)+(1,)*(n-4*k),0)]
        for t in M.types:
            y=inv_partner(t,k)
            assert inv_partner(y,k)==t
            if y==t: assert same_type_supported(M,c,t)
            else: assert M.entry(ids[t,0],ids[y,0],c)>0
            cnt[0]+=1
    for k in range(3,n+1,2):
        target=(k,)+(1,)*(n-k)
        c=ids[target,int(split(target))]
        swaps=single_swaps(n,k,M.types)
        for t in M.types:
            y=swaps.get(t,t)
            if y==t: assert same_type_supported(M,c,t)
            elif t==target or y==target:
                assert M.entry(ids[(1,)*n,0],c,c)>0
                if split(target):
                    u=ids[target,-1]
                    assert M.entry(u,u,c)>0
            else: assert M.entry(ids[t,0],ids[y,0],c)>0
            cnt[1]+=1
    for c,(u,s) in enumerate(L):
        m=n-u.count(1)
        if not m or 5*m>n: continue
        mult=tuple(i for i in u if i>1)
        seen=set()
        for t in M.types:
            if same_type_supported(M,c,t): continue
            d=next(i for i in (1,2,3) if t.count(i)>=m)
            y=change(t,(d,)*m,tuple(d*j for j in mult))
            assert y not in seen and not split(y) and not split(t)
            seen.add(y)
            assert M.entry(ids[t,0],ids[y,0],c)>0 and same_type_supported(M,c,y)
            cnt[2]+=1
    return cnt

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    sums=[0,0,0,0]
    for n in range(5,21):
        counts=verify(ClassMath(n,0))
        sums=[a+b for a,b in zip(sums,counts)]
        print(n,*counts)
    for n in range(8,401,4):
        for k in range(3,n+1,2):
            exceptional_fpf(n,k)
    print("Checked involution rows, odd cycle rows, sparse swaps, 3-cycle-power rows:",*sums)
    print("Checked exceptional fixed-point-free partner types up to degree 400.")
