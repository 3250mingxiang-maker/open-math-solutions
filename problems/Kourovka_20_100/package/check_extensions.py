"""Audit arithmetic, actual sparse lifts and switches for Sections 9A.2, 9A.3 and 9B.
The finite samples are implementation checks, independent of the general proofs."""
from fractions import Fraction as F
from itertools import permutations
from random import Random
from collections import Counter


def arithmetic():
    # e < 11/4, e.g. by summing through degree 4 and bounding the tail.
    assert F(65,24)+F(1,120)*F(6,5)<F(11,4)
    for q,r,L,b in [(24,143,3,40),(24,511,6,13),(16,1023,32,10)]:
        assert F(11*q*r,2*2**20)*(1+F(1,L))<F(1,b)
        assert r*r<b**L
    assert F(88,128)*F(65,64)<F(7,10)
    assert 256*65**2*F(7,10)**64 < 1
    assert F(66,65)**2 * F(7,10) < 1
    for q,r in [(24,80),(16,512)]:
        val=(F(8,q)+F(1,r)+F(18,r)/(1-F(6,q)))/(1-F(2,r))
        assert val < F(2,3)
        print('with extra forbidden cells, W ratio at',r,'<=',val)
    assert F(2,128)+F(1,16384)+F(4,256)<F(9,256)
    assert F(3,16)**2==F(9,256)
    assert F(3,8)*F(5,4)==F(15,32)
    assert 4096*(1-2*F(15,32))>8
    assert F(1,5)-F(3,16)==F(1,80) and 4096>80*(21+27+3)
    print('PASS numerical inequalities in 9A.2 and 9B')


def assign(m,D,h,R,T,a,rng):
    """A non-full set of residues with its hole outside D. Work modulo 2m."""
    assert h not in D and h not in R and set(D)<=set(R)
    assert len({(x+y)%m for x,y in R.items()})==len(R)
    assert len({(x+d)%m for x in [a]+T for d in D})==len(D)*(len(T)+1)
    Z=list(R.values())+[a]+T
    assert max(Counter(Z).values())==2 and Z.count(a)==2
    # Prepare actual lifts of each position and label.
    def lifts(A):
        vals={}
        for x in A:
            if x not in vals:vals[x]=[x+m*rng.randrange(2)]
            else:vals[x].append((vals[x][0]+m)%(2*m))
        return vals
    xl,bl=lifts(Z),lifts(list(R)+[h]+D)
    allX=sorted(y for l in xl.values() for y in l)
    allB=sorted(y for l in bl.values() for y in l)
    def trial(anc,Tp):
        w=next(x for x,y in R.items() if y==anc)
        for ts in permutations(Tp):
            extra={-1:anc,**dict(zip(D,ts))}
            pos={-1:h,**{d:d for d in D}}
            outputs={(extra[i]+pos[i])%m:i for i in extra}
            if len(outputs)!=len(extra):continue
            mate={-1:w,**{d:d for d in D}}
            graph={i:outputs[(q+R[q])%m] for i,q in mate.items()
                   if (q+R[q])%m in outputs}
            left=set(extra)
            order=[]
            while left:
                free=left-set(graph.values())
                if not free:break
                i=min(free)
                graph.pop(i,None)
                left.remove(i)
                order.append(i)
            if left:continue
            # Cycles are absent. Lift and verify the actual products.
            xx={('r',i):xl[x][0] for i,x in R.items()}
            # Repeated residual labels may need both lifts.
            for x in set(R.values()):
                js=[i for i in R if R[i]==x]
                for k,i in enumerate(js):xx['r',i]=xl[x][k]
            xx.update({i:xl[x][-1] for i,x in extra.items()})
            bb={('r',i):bl[i][0] for i in R}
            bb.update({i:bl[x][-1] for i,x in pos.items()})
            def val(i):return (xx[i]+bb[i])%(2*m)
            for i in order:
                if any(val(i)==val(('r',j)) for j in R):
                    b=('r',mate[i])
                    v=xx if i==-1 else bb
                    v[i],v[b]=v[b],v[i]
            assert sorted(xx.values())==allX and sorted(bb.values())==allB
            assert len(set(map(val,xx)))==len(allX)
            return True
        return False
    if trial(a,T):return 'ordinary'
    assert len(D) in (2,3)
    for x in T:
        if x in R.values() and trial(x,[a]+[t for t in T if t!=x]):
            return 'changed anchor'
    raise AssertionError('no lift found')


def check_lifts(rng):
    C=Counter()
    # A deliberately forced r=3 case. All three placements of x=10 are
    # forbidden by the anchor output, a loop and the cycle via the anchor.
    for r in (3,4,5,6):
        for case in range(100):
            m=4*r**3+101
            D=list(range(r))
            T=[(r+7)*(i+1) for i in range(r)]
            h=rng.randrange(r,m)
            R={}
            if r==3 and case<10:
                h=10
                R={1:10,2:8,12:0}
            used={(x+y)%m for x,y in R.items()}
            s=2*r*(r*(r-1)+1)+1
            B=list(D)+[i for i in R if i not in D]
            B+=rng.sample(sorted(set(range(m))-set(B)-{h}),s-1-len(B))
            if not R:
                u=rng.choice(B)
                R[u]=0
                used.add(u)
            for x in B:
                if x in R:continue
                while True:
                    y=rng.randrange(1,m)
                    if y not in R.values() and (x+y)%m not in used:break
                R[x]=y
                used.add((x+y)%m)
            result=assign(m,D,h,R,T,0,rng)
            if r==3 and case<10:assert result=='changed anchor'
            C[result]+=1
    print('PASS sparse lifts',dict(C))


def check_two(rng):
    # Exercise both the choice before assigning the extras and the second
    # change required by an ordinary loop together with a fixed-arrow cycle.
    m=137
    a,b,y=0,10,33
    D=[0,1]
    Delta={(u-v)%m for u in D for v in D}
    assert not (set([b-a,2*(b-a)]) & Delta)
    assert all((y-v)%m not in Delta for v in [a,b,2*a-b,2*b-a])
    C=Counter()
    for case in range(160):
        h=(50,10,11,rng.randrange(2,m))[case%4]
        R={0:b,1:49,11:a} if case%4==0 else {0:a,1:b}
        used={(x+t)%m for x,t in R.items()}
        for z in rng.sample(sorted(set(range(m))-set(R)-{h}),43-len(R)):
            while True:
                t=rng.randrange(m)
                if t not in R.values() and (t+z)%m not in used:break
            R[z]=t
            used.add((z+t)%m)
        for anchor,other in ((a,b),(b,a)):
            if (h+anchor)%m not in {(v+d)%m for v in (other,y) for d in D}:break
        else:raise AssertionError
        result=assign(m,D,h,R,[other,y],anchor,rng)
        if case%4==0:assert result=='changed anchor'
        C[anchor,result]+=1
    print('PASS two-pair examples',dict(C))
    for q in range(2,128):
        for d in range(1,q):
            delta={0,d,-d%q}
            bad={v for v in range(q) if v in delta or 2*v%q in delta}
            assert len(bad)<=8
            for v in bad-delta:
                if 2*d%q in {0,v,-v%q}:
                    from math import gcd
                    assert q//gcd(d,v,q)<=5
    print('PASS difference tests in cyclic quotients of orders 2..127')


def check_switches(rng):
    # Small exact examples exercise the switch algorithm without assuming the
    # sufficient numerical bound (6). We check the measured incidence directly.
    p=1000003
    assert all(p%i for i in range(2,1001))
    counts=Counter()
    for _ in range(80):
        n=113
        b=rng.sample(range(1,n+1),n)
        # Prescribe a unique clash. Plant three other owners for the three new colors.
        x=[0]*n
        x[0]=1
        x[1]=b[0]*pow(b[1],-1,p)%p
        x[2],x[3]=rng.sample(range(2,p),2)
        plan=[(0,2),(2,3),(3,0)]
        for i,(u,v) in enumerate(plan,4):x[i]=x[u]*b[v]*pow(b[i],-1,p)%p
        def cell(i,j):return x[i]*b[j]%p
        if len(set(x[:7]))<7 or len({cell(i,i) for i in range(7)})!=6:continue
        C={cell(i,i) for i in range(7)}
        for i in range(7,n):
            while True:
                x[i]=rng.randrange(1,p)
                if x[i] not in x[:i] and cell(i,i) not in C:break
            C.add(cell(i,i))
        assert len(C)==n-1 and len(set(x))==n
        inds=range(n)
        flags=[[cell(i,j) in C for j in inds] for i in inds]
        assert 16*sum(map(sum,flags))<=3*n*n
        assert all(5*(sum(flags[i])+sum(v[i] for v in flags))<=4*n for i in (4,5,6))
        used={cell(i,j) for i,j in plan}
        forbid={0,2,3,4,5,6}
        for u in (4,5,6):
            for z,t in permutations(sorted(set(inds)-forbid),2):
                cyc=[(u,z),(z,t),(t,u)]
                fresh={cell(i,j) for i,j in cyc}
                if len(fresh)==3 and not fresh & (C|used):break
            else:raise AssertionError
            used.update(fresh)
            forbid.update((z,t))
            plan.extend(cyc)
        q=dict(plan)
        assert len({q.get(i,i) for i in inds})==n
        assert len({cell(i,q.get(i,i)) for i in inds})==n
        counts['three extra switches']+=1
    assert counts['three extra switches']>=70
    print('PASS switch examples',dict(counts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    arithmetic()
    rng=Random(2001002)
    check_lifts(rng)
    check_switches(rng)
    check_two(rng)

