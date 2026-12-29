"""Check the construction in Section 9A on cyclic groups, including its sign choices.
Only the arithmetic inequalities are used as an optional numerical audit of the proof.
"""
from itertools import permutations
from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random


def residual(m, labels, rng):
    # Place m-1 labels on C_m with one spare, then move its hole to zero by translation.
    assert len(labels)==m-1
    available=set(range(m))
    used={}
    for x in labels:
        u,v=rng.sample(sorted(available),2)
        c=(u+v+x)%m
        y=(v+x)%m
        path=[]
        while y in used:
            w,z=used.pop(y)
            assert (c-y)%m==u
            path.append(((u+z)%m,u,z))
            y=(c-w)%m
            u=w
        for y,j,z in path:
            assert y not in used
            used[y]=(j,z)
        assert (v+x)%m not in used
        used[(v+x)%m]=(v,x)
        available=set(range(m))-{j for j,z in used.values()}
    h,=available
    R={(u-h)%m:x for u,x in used.values()}
    assert sorted(R)==list(range(1,m))
    assert sorted(R.values())==sorted(labels)
    assert len({(u+x)%m for u,x in R.items()})==m-1
    return R


def lift(m,X,B,R,D,anchor,bycol):
    # X and B are actual residues mod 2m. R contains the remaining labels.
    # The extra row indexed by -1 is the anchor, at projected column 0.
    r=len(D)
    S={-1:anchor,**bycol}
    cols={-1:0,**{d:d for d in D}}
    C={i:(S[i]+cols[i])%m for i in S}
    if len(set(C.values()))<r+1:return False
    # Each vertex controls one switch, whose other end can affect another vertex.
    mate=next(u for u,x in R.items() if x%m==anchor%m)
    Cinv={c:i for i,c in C.items()}
    link={0:-1}
    for i in S:
        if i==0:continue
        u=mate if i==-1 else i
        if (u+R[u])%m in Cinv:
            link[i]=Cinv[(u+R[u])%m]
    queue=[i for i in S if i not in link.values()]
    order=[]
    while queue:
        i=queue.pop()
        order.append(i)
        if i in link:
            j=link.pop(i)
            if j not in link.values():queue.append(j)
    if len(order)!=r+1:return False
    # Keep explicit lifts for all cells. The keys ('b',u) mark the base layer.
    L=S.copy()
    P={}
    for u,x in R.items():
        L['b',u]=x
        P['b',u]=next(y for y in B if y%m==u)
    for d in D:
        P[d]=next(y for y in B if y%m==d and (not d or y!=P['b',d]))
    P[-1]=(P[0]+m)%(2*m)
    def val(i): return (P[i]+L[i])%(2*m)
    for i in order:
        if any(val(i)==val(('b',u)) for u in R):
            if i==-1:
                L[i],L['b',mate]=L['b',mate],L[i]
            else:
                j=-1 if i==0 else ('b',i)
                P[i],P[j]=P[j],P[i]
    assert sorted(P.values())==sorted(B)
    assert sorted(L.values())==sorted(X)
    assert len({val(i) for i in L})==m+r
    return True


def test(m,r,rng,mode):
    D=[0]+rng.sample(range(1,m),r-1)
    B=[u+m*rng.randrange(2) for u in range(m)]
    B.extend((B[d]+m)%(2*m) for d in D)
    if mode==0:
        X=rng.sample(range(2*m),m+r)
    elif mode==1:
        X=[u+m*rng.randrange(2) for u in range(m)]
        X.extend((X[d]+m)%(2*m) for d in rng.sample(range(m),r))
    else:
        X=[a for i in rng.sample(range(m),(m+r+1)//2) for a in (i,i+m)][:m+r]
    groups=defaultdict(list)
    for x in X:groups[x%m].append(x)
    a=rng.choice([z for z in groups if len(groups[z])==2])
    anchor=groups[a][0]
    if r==1:
        y=rng.choice([z for z in groups if z not in (a,(2*a-sum(X))%m)])
        T=[groups[y][0]]
    else:
        cand=list(groups)
        rng.shuffle(cand)
        avoid={(a+d)%m for d in D}
        T=[]
        for z in cand:
            colors={(z+d)%m for d in D}
            if not colors & avoid:
                T.append(groups[z][0])
                avoid.update(colors)
            if len(T)==r:break
        assert len(T)==r
    R=residual(m,[x for x in X if x not in T+[anchor]],rng)
    if r==1:
        if lift(m,X,B,R,D,anchor,dict(zip(D,T))):return 'first'
        gap=(a+y-sum(X))%m
        R2={(gap-u-x)%m:x for u,x in R.items()}
        assert sorted(R2)==sorted(R)
        assert lift(m,X,B,R2,D,anchor,dict(zip(D,T)))
        return 'reflected'
    for perm in permutations(T):
        if lift(m,X,B,R,D,anchor,dict(zip(D,perm))):return 'first'
    assert r==2
    t=R[D[1]]%m
    swap=next(x for x in T if x%m==t)
    bycol={0:next(x for x in T if x!=swap),D[1]:anchor}
    assert lift(m,X,B,R,D,swap,bycol)
    return 'reanchored'


def arithmetic():
    assert 2*79*(79*78+1)<2**20
    assert F(132*143,2**20-143)<F(1,50)
    assert F(132*511,2**20-511)<F(1,15)
    assert 2**20<50**4 and 2**20<15**7
    assert F(88,127)<F(7,10)
    assert 2048*33*F(7,10)**33<1
    for r0,q in [(80,24),(512,16)]:
        # Sum over the resources of one specified column and one specified label.
        bound=F(8,q)-F(7,r0)+F(4,r0)+F(18,r0)/(1-F(6,q))
        assert bound/(1-F(2,r0))<F(2,3)
        print('upper bound for log loss',r0,q,float(bound/(1-F(2,r0))))
    print('PASS inequalities')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    arithmetic()
    rng=Random(2100)
    tests=Counter()
    for r in range(1,7):
        m=max(4,2*r*(r*(r-1)+1)+1) if r>1 else 4
        for trial in range(600 if r<4 else 60):
            tests[r,test(m+rng.randrange(9),r,rng,trial%3)]+=1
    print('PASS lifts',sum(tests.values()),dict(tests))

