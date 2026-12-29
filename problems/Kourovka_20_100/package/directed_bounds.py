"""Exact rational arithmetic for the directed switching thresholds."""
from fractions import Fraction as F
from math import factorial

def check(a,h,k,delta,g,w):
    n=2**w
    eta=g
    # Exp(0.7)>2 and exp(1)>3/2, so log(3n/2)<0.7w+1.
    assert sum(F(7,10)**i/factorial(i) for i in range(5))>2
    bound=F(46,100)*(F(7*w,10)+F(5,2))+F(27,100)
    assert 3*bound**2/n<g**2*eta
    z=1
    for _ in range(h):
        z=a*z+delta+g+eta+F(3,n)
    assert z<F(49,100)
    assert 2*(F(49,100)*n+1)+6<n
    C=3*sum(k**j for j in range(h+1))
    tail=k*((1-delta)**(k-1)+(k-1)*delta*(1-delta)**(k-2))
    bad=F(k**2*(1+C)+k**3*C+k**4,1)/(delta*n)
    assert tail+bad<1
    print('N/n >=',1/a,'n >= 2^',w,'levels',h,'sample',k,'z',round(float(z),8),
          'union bound',round(float(tail+bad),8),'cap',C)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    for a,h,k,b,g,w in [(F(1,2),2,55,145,5,34),(F(2,3),3,100,80,2,46),
                         (F(4,5),6,155,56,1,76),(F(9,10),12,365,26,1,135)]:
        check(a,h,k,F(b,1000),F(g,1000),w)
    print('PASS all directed switching inequalities')
