"""Self-contained exact rational certificate for the remaining density range.

No external packages, approximate roots or logarithms. Each accepted interval
is proved with endpoint inequalities. Binary searches only find parameters,
which are checked explicitly. Use Python 3 with assertions enabled.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from functools import lru_cache

def root(x, n=2):
    """Upper rational enclosure of the positive nth root."""
    x=F(x)
    assert x>=0 and n>=2
    unit=10**8
    t=x.numerator*unit**n//x.denominator
    if n==2:
        lo=isqrt(t)
    else:
        lo,hi=0,1<<((t.bit_length()+n-1)//n)
        while hi-lo>1:
            a=(hi+lo)//2
            if a**n<=t:lo=a
            else:hi=a
    assert lo**n<=t<(lo+1)**n
    return F(lo+1,unit)

@lru_cache(None)
def exp_low(x):
    return sum(x**j/factorial(j) for j in range(50))

def log_upper(x):
    for j in range(1000,1201):
        if exp_low(F(j,100))>x:return F(j,100)
    raise AssertionError(x)

def endpoints(l,A):
    q=1-A
    N=max(65536/A,6146/(1-l))
    D=max(F(6146),65536*q/A)
    # Shorter interval, one column removed. Bound decreases on [N,infinity).
    assert N>=65536 and D>=6146
    eta=(root(N+1)*(F('.46')*(log_upper((N+1)/2)+F('1.5'))+F('.27'))+1)/N
    return q,D,eta

def check_moment(l,A,k,r,L,params):
    q,D,eta=params
    K=A/(q*L**2)
    if K<1:return True # sum of squares already rules it out
    # Mean of the directions weighted by (r-1)st powers is at least z*lambda.
    coeff=(K-1)*F(r-3,r-2)**(r-3)/(r-2)
    def valid(j):
        z=F(j,1000)
        return 1-z>=coeff*z**(r-2)
    low,high=0,1001
    while high-low>1:
        mid=(low+high)//2
        if valid(mid):low=mid
        else:high=mid
    assert valid(low)
    R=L*F(low,1000)
    if R>1 or q*R>A: return True
    row=eta*root(1/q)
    column=min(L*root(1-l),root((1-l)*A*L**2+eta*A))
    cells=eta*root(1/l)
    base=row+column+cells*root(2-2*R)
    ends=(A-q*R+row*root(2*(1-q*R/A)))/k
    collisions=F(3*(k-1),1)/D
    # N^(1/(r-2))/D decreases as D increases with q fixed.
    tube=(1+root(D/q,r-2)*2*(k+1)/(D*L))**(r-2)
    curvature=2*(r-1)*(k+3)*(A+cells)*root(K,r-3)*tube/(D*L)
    return base+ends+collisions+curvature<R

def find_lambda(l,A,k,r,params):
    low,high=0,1000
    while high-low>1:
        mid=(low+high)//2
        if check_moment(l,A,k,r,F(mid,1000),params): high=mid
        else:low=mid
    L=F(high,1000)
    assert 0<L<1 and check_moment(l,A,k,r,L,params),(l,A,L)
    return L

def cut(l,A,L,params,x,y,rev):
    """For sets of fraction in [x,y], either full-group or B-restricted bound."""
    q,D,eta=params
    u,v=(1-y,1-x) if rev else (x,y)
    assert 0<u<=v<1
    old=L*root(A**2+(1-l)/min(u*(1-u),v*(1-v)))
    new=eta*root((1/u-l)/q)+root((1-l*v)/(1-v)*A*(L**2+eta/q))
    assert min(old,new)<l
    return (1-y)*(l-min(old,new))

# Upper a in thousandths, path layers, even moment, forward/backward
# deletion thresholds and lower bounds for the cut (all in thousandths).
# Same bound throughout unless the last two entries differ; when different,
# the transition is at .36 and both deletion thresholds are .18.
BANDS=[
 (600,17,20,180,300,46,46),
 (700,15,18,180,300,63,63),
 (760,14,18,180,300,70,70),
 (800,13,16,200,280,80,80),
 (840,12,16,200,280,93,93),
 (870,11,16,180,180,121,108),
 (900,10,14,180,180,136,114),
 (920, 9,14,180,180,146,119),
 (930, 9,14,180,180,150,122),
 (940, 9,14,180,180,160,128),
 (955, 9,14,180,180,165,137)]
def growth(A,h,H):
    """Lengths for three successive owner cycles. State in units of m."""
    D=max(F(6146),65536*(1-A)/A)
    M=A/(1-A)
    prev=0
    table=[]
    # keep lower bounds on a grid so the sizes of numerators stay small
    def down(z):return F(int(z*10**10),10**10)
    for p in map(F,('.012','.009','.004')):
        # at most prev+5 forbidden vertices and prev+5 forbidden colors
        assert h>p+(2*prev+11)/D
        G=1;R=0
        for glob in (True,False):
            y=down(p/M) if glob else F(0)
            for top,bound in [(F('.36'),h),(F('.501'),H)]:
                while y<top:
                    gain=bound-p-(2*prev+11+G+R)/D
                    assert gain>0,(A,prev,G,R,gain)
                    if glob:
                        z=down(y*(1+gain));G+=1
                    else:
                        z=down(y+gain*max(y,1/M));R+=1
                    assert z>y
                    y=z
                # The actual set may have passed the threshold earlier.
                # Its overshoot is unknown. Start the next stage at top.
                y=top
        table.append((G,R))
        prev+=G+R
    return table
def verify():
    i=399
    total=0
    checks=0
    for j,k,r,rf,rb,h1,h2 in BANDS:
        assert i<j<=955 and r>=6 and r%2==0 and k>=2
        assert rf+rb<=480 and h1>=h2>0
        assert h1==h2 or max(rf,rb)*2<=360
        worst=[F(1),F(1)]
        maxlam=0
        for a in range(i,j):
            l,A=F(a,1000),F(a+1,1000)
            params=endpoints(l,A)
            L=find_lambda(l,A,k,r,params)
            maxlam=max(maxlam,L)
            total+=1
            for rev,start in enumerate([rf,rb]):
                stop=max(501,2*start)
                for x in range(start,stop,5):
                    y=min(stop,x+5)
                    z=cut(l,A,L,params,F(x,1000),F(y,1000),rev)
                    part=int(y>360)
                    assert z>=F((h1,h2)[part],1000),(a,x,y,rev,L,z,int(z*100000))
                    worst[part]=min(z,worst[part])
                    checks+=1
        T=growth(F(j,1000),F(h1,1000),F(h2,1000))
        print('PASS band',i,j,'max lambda bound',int(1000*maxlam),'min cuts x 100000',*[int(100000*b) for b in worst],'cycles',T,'sum',sum(x+y for x,y in T),flush=True)
        i=j
    assert i==955 and total==556
    print('PASS density intervals',total,'cut intervals',checks,'cycle budgets',len(BANDS)*3)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify()
