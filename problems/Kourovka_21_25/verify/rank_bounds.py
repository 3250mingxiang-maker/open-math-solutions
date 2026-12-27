"""Exact rational estimates for rank_bounds.md. No floating-point acceptance tests."""
from math import comb, factorial, isqrt, prod, gcd
from fractions import Fraction as F
from functools import cache
from profiles import profiles

SCALE = 10**6

def ceil_log2(x):
    return x.numerator.bit_length() - x.denominator.bit_length() + 1

def power_upper(c, x, exponent):
    """Round c * x**exponent upward in millionths, using integer powers."""
    assert c>0 and 0<x<1 and exponent>0
    if ceil_log2(c*SCALE) + exponent*ceil_log2(x) <= 0:
        return F(1, SCALE)
    a,b = exponent.as_integer_ratio()
    f = (c*SCALE)**b*x**a
    hi, lo = 1, 0
    while hi**b*f.denominator < f.numerator:
        hi*=2
    while lo+1<hi:
        m=(hi+lo)//2
        if m**b*f.denominator < f.numerator:
            lo=m
        else:
            hi=m
    return F(hi,SCALE)

def count_bound(n,Q,omit=False):
    # Upper bound at Q, allowed linear growth q/Q.
    if n<32:
        # Combined class bound from class_count.md.
        divisors=sum(n%i==0 for i in range(1,n+1))
        geom=Q+1+(3*n+1)//2+5*divisors+3*(n-1).bit_length()+8
        s12=0 if omit else (2*n**3+36*n**2*(isqrt(n)+1)+1988)
        return 8*(geom+s12+15*n+35)+n
    return 2*n**5*3+n*Q  # n <= 95 < 3**5

def extra(n,H):
    if H=='B' or (H=='-' and n%4==0) or (H=='S' and n%4==2):
        return 0
    return 4 if n==10 else 16

def special_exponent(n,H):
    return F(1,2)-F(1,n)-F(1,n if H=='S' else n-2)

def factors(n,H,Q,k,e,t,a,rv=None):
    h=1 if H=='S' else -1
    def I(u):
        if H=='S' or u==0:
            return F(Q**(u*(u+h)//2))
        return 2*Q**(u*(u-1)//2)*(1+(F(1,Q**(u//2)) if u%2==0 else 0))
    L=n*(n+h)//2
    g=F(Q**L,8)
    y=I(a)*factorial(t)*F(2*k*(Q**k+int(e==-1)),rv or (2*k+1))**t
    dy=a*(a+h)//2+k*t
    xx=[]
    for i in range(1,t+1):
        u=n-2*k*i
        x=I(u)*Q**(k*i*i)*(2 if e==-1 else 1)
        dx=u*(u+h)//2+k*i*i
        xx.append((x,dx))
    x,dx=min(xx)
    return y,dy,x/g,dx-L

def nonsub(n,H,Q,ps):
    # Each inequality is checked per profile, with the same class bound.
    def part(classes,exp,drift):
        if classes==0:
            return F(0),None
        data=[]
        for p in ps:
            y,dy,x,dx=factors(n,H,Q,*p)
            assert dy+exp*dx+drift<=0,(n,H,Q,p,exp,dy,dx)
            data.append((power_upper(classes*y,x,exp),p))
        return max(data)
    return (part(count_bound(n,Q),F(1,2)-F(1,n),1),
            part(extra(n,H),special_exponent(n,H),0))

def moving(n,H,Q,ps):
    """Apply (8) with exact subset counts. Every retained Q-exponent is checked."""
    total=F(0)
    for h in (0,1):
        for d in range(1,n//2+1):
            o=d*(n-d)-h*d*(d+1)//2
            A=B=C=0
            def spaces(a,j,both):
                if j<0 or j>a or (h and 2*j>a) or (H=='S' and not h and j%2):
                    return 0
                w=j*(a-j)-h*j*(j-1)//2
                assert w>=0 and (2 if both else 1)*w<=o
                return (1 if j==0 or j==a else (4 if Q==2 else 2))*Q**w
            for k,e,t,a in ps:
                A=max(A,spaces(a,d,False))
                if h:
                    if e==-1:
                        continue
                    if d==k:
                        C=max(C,2*t)
                    b=sum(comb(t,l)*2**l*spaces(a,d-k*l,True)
                          for l in range(1,min(t,d//k)+1))
                else:
                    if e==-1 and d==2*k:
                        C=max(C,t)
                    b=sum(comb(t,l)*spaces(a,d-2*k*l,True)
                          for l in range(1,min(t,d//(2*k))+1))
                B=max(B,b)
            total+=F((4 if h else 32)*(2*C*A+B*B),Q**o)
    return total

def lines(n,H,Q,ps):
    a=max(p[3] for p in ps)
    if H=='S':
        # Add the larger even-characteristic cost for all q, even odd ones.
        return (F(1,Q-1)+F(2,1-F(1,Q**(n//2))))*F(1,Q**(n-2*a))
    if Q==2:
        assert n>=48
        return F(3,4)
    return ((Q**a+Q**(1+(a+1)//2))**2 /
             ((Q-1)*Q**n*(1-F(1,Q**(n//2-1))-F(1,Q**(n-1)))))

@cache
def calculate(n,H,Q):
    assert 8<=n<=95 and (H=='B')==(n%2==1) and H in ('B','S','+','-')
    assert n!=8 or H=='S'
    ps=tuple(profiles(n,H))
    x,z=nonsub(n,H,Q,ps)
    y=lines(n,H,Q,ps)
    v=moving(n,H,Q,ps)
    return x[0]+z[0]+y+v, (x,z,y,v,len(ps))

def report(n,H,Q):
    total,((x,p),(z,r),y,v,t)=calculate(n,H,Q)
    def up(u):
        return (u.numerator*SCALE+u.denominator-1)//u.denominator
    return (n,H,Q,*(up(i) for i in (x,z,y,v,total)),p,r,t)
