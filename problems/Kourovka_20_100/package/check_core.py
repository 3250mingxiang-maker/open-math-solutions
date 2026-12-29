"""Exact inequalities and a forced two-level repair for Section 16."""
from fractions import Fraction as F
from math import factorial
from random import Random

def bounds():
    n=16384
    # 3.14 < pi < 22/7. The two multipliers bound sqrt(2)/pi and pi/12.
    assert (F(46,100)*F(314,100))**2>2 and F(22,7*12)<F(27,100)
    assert sum(F(7,10)**i/factorial(i) for i in range(5))>2
    ranges=[('2.5','2.6',10),('2.6','3',11),('3','4',11),
            ('4','8',12),('8','16',12),('16','40',13)]
    caps=[F(444,1000),F(342,1000)]
    for lo,hi,c in ranges:
        l,u=F(lo),F(hi)
        v=u+F(1,1000)
        assert sum(F(c**i,factorial(i)) for i in range(40))>v*n/2
        W=F(46,100)*(c+F(3,2))+F(27,100)
        ans=[]
        for r,h in zip([1,F(751,1000)],caps):
            a=r/l
            var=W**2*v/n*r*(1-1/u)*(1-r/u)
            assert h>a and (h-a)**2>var
            ans.append(round(float(a)+float(var)**0.5,7))
        print('ratio',l,u,'log cap',c,'T/n^2 upper estimates',*ans)
    assert F(2,128)+F(1,n)+F(4,40)<caps[1]**2
    for r,h in zip([F(3,4),F(49,100)],caps):
        for x in (r,1):assert x*(1-F(3,100)-F(1,2*n)-x/2)>h
    assert F(3,4)+F(1,n)<F(751,1000)
    assert n>2*(F(49,100)*n+1)+6
    assert 3+3*4+12*4==63
    b=F(3,100)-F(189,n)
    assert b*n>3 and b*(b*n-3)>5
    print('PASS analytic and graph inequalities; walks/n >=',b*(b*n-3))

def forced(rng):
    # Standalone illustration on a smaller array. Require all 3 secondary
    # and all 12 tertiary cycles. Avoiding the success of a shorter route
    # here is deliberate; the proof permits either choice.
    p=1000003
    n=192
    b=rng.sample(range(1,n+1),n)
    x=[None]*n
    x[0],x[1],x[2]=rng.sample(range(1,p),3)
    x[-1]=x[0]*b[0]*pow(b[-1],-1,p)%p
    def cell(i,j):return x[i]*b[j]%p
    def cyc(A):return list(zip(A,A[1:]+A[:1]))
    plan=[cyc([0,1,2])]
    plan.extend(cyc([i,6+3*k,7+3*k,8+3*k]) for k,i in enumerate(range(3,6)))
    plan.extend(cyc([i,27+3*k,28+3*k,29+3*k]) for k,i in enumerate(range(15,27)))
    for i in list(range(6,15))+list(range(27,n-1)):
        x[i]=rng.randrange(1,p)
    for edges,start in [(plan[0],3),(sum(plan[1:4],[]),15)]:
        for i,(a,z) in enumerate(edges,start):
            x[i]=cell(a,z)*pow(b[i],-1,p)%p
    D=[cell(i,i) for i in range(n)]
    if len(set(x))!=n or len(set(D))!=n-1:return False
    # Require every new color on the last level to be fresh and all 63 distinct.
    new=[cell(i,j) for c in plan for i,j in c]
    if len(set(new))!=63 or set(new[15:])&set(D):return False
    assert D[0]==D[-1]
    A1=set(range(15,n))
    A2=set(range(3,n))
    F=[set(D),{D[i] for i in range(n) if i not in A1}|{D[0]},
       {D[i] for i in range(n) if i not in A2}|{D[0]}]
    if any(cell(j,i) in set(D)|set(new) for c in plan[1:] for i,j in c):return False
    for A,forbid in [(A1,F[0]),(A2,F[1])]:
        for i in A:
            assert sum(i!=j and cell(i,j) not in forbid and cell(j,i) not in forbid
                       for j in A)*100>=3*n
    changed={};pending=set();used=set()
    for k,c in enumerate(plan):
        level=2 if not k else 1 if k<4 else 0
        u=c[0][0]
        if k:pending.remove(u)
        assert not set(dict(c))&(set(changed)|pending)
        for i,j in c:
            assert cell(i,j) not in used|F[level]
            if level<2:
                assert cell(j,i) not in F[level]
            used.add(cell(i,j))
        changed.update(c)
        for i,j in c:
            if cell(i,j) in D:
                t=D.index(cell(i,j))
                if t not in changed:pending.add(t)
    assert not pending and len(changed)==63
    assert len({changed.get(i,i) for i in range(n)})==n
    assert len({cell(i,changed.get(i,i)) for i in range(n)})==n
    return True

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    bounds()
    rng=Random(201003)
    count=sum(forced(rng) for _ in range(100))
    assert count>=80
    print('PASS planted 63-index repairs',count)
