"""Rational endpoint checks for the inequalities in Sections 18--22.

No floating-point arithmetic, finite-field search or imported probability code.
The monotonicity arguments and the probabilistic existence proofs are on paper.
"""
from fractions import Fraction as F
from math import isqrt, factorial

def rt(x, upper=True):
    x=F(x)
    r=10**20
    floor=isqrt((x.numerator*r*r)//x.denominator)
    assert F(floor,r)**2<=x<F(floor+1,r)**2
    return F(floor+int(upper),r)

def log2_bounds():
    # exp(.69) < 2 < exp(.70), using a geometric bound on the tail.
    def low(x):return sum(x**i/factorial(i) for i in range(11))
    c=F(69,100)
    assert low(c)+c**11/factorial(11)/(1-c/12)<2<low(F(7,10))

def rounded():
    w=46
    N=2**w
    h=F(1,8*N)
    q=1-h
    assert F(93,10)**2*w*3<N
    assert (F(35,100)*w+h)*8<3*w
    assert F(35,100)*w*h*N+h*h*N+F(1,2)<F(1,10)*F(93,10)*q*w
    assert 9/(q*q*(2-h))<F(46,10)
    assert F(455,100)/(F(93,10)*q)<F(1,2)
    assert F(455,100)**2>4*(F(46,10)+F(1,2))
    # P sqrt(N) <= 18 w exp(-w/4), use positive exponential partial sum.
    assert 2-F(5,2)*F(7,10)==F(1,4)
    assert 18*w/sum(F(w,4)**i/factorial(i) for i in range(32))<F(1,100)
    assert F(93,10)*(1+F(35,100)*w+h)<F(349,100)*w
    assert F(349,100)*w*rt(w)*rt(F(3,N))<1
    assert F(2,100)/F(999,1000)<F(1,100)*w*rt(w,False)
    print('PASS rounding variance, drift, tail, success probability, expected losses')

def dense():
    w = 56
    N = 2**w
    alpha, rho = F(1,13), F(1,27)
    eps = F(3,1000)
    assert alpha*(1-alpha)**9 > rho
    u = F(885,1000)
    assert 1-eps-F(1001,1000)*3*rho > u
    lam = (1-u)/u
    assert 5*lam < 1
    corr = F(5,2)*lam/(1-5*lam)
    assert corr < 1 and (1+corr)/(u*(1-lam/2)) < F(5,2)
    print('PASS centered fractional correction and minimum activation probability')

    # A coin is used by at most four trials per requested slot, counting its type.
    L = 32
    assert 4*8 <= L and 10 <= L
    assert 100*(6*N)**8 < 2**(9*w) and 9*F(7,10) < F(13,2)
    target = F(13,2)*w
    assert F(1,1000)**2*3*rho*N/(4*L) > target
    lower = {4:(F(1,100),F(94,100)), 8:(F(33,100),F(605,1000))}
    for j, (eta, mult) in lower.items():
        base = 1-4*j*eps-F(336,N)
        assert base*(1-eta) > mult
        assert eta**2*base*rho**j*N/(2*L) > target
    assert 28*6*3*8 == 4032
    V = {}
    for j in (3,5,6,7,8):
        eta, mult = (F(18,1000),F(102,100)) if j <= 6 else (
            (F(1,10),F(111,100)) if j == 7 else (F(45,100),F(148,100)))
        V[j] = mult*rho**j*N
        assert (1+eta)*(rho**j*N+4032) < V[j]
        assert eta**2*rho**j*N/(4*L) > target
    print('PASS lower and upper count tails for all request sizes at 2^56')

    m4, m8 = F(94,100)*rho**4*N, F(60,100)*rho**8*N
    assert 8*8*3*2+32+64 == 480
    assert F(605,1000)*rho**8*N - 480 > m8
    A, B = 2/(rho**4*N), 3/(rho**2*N)
    assert 1/m4 <= A and V[6]**2/(m4**2*m8) < A
    assert V[8]*V[6]/(m4**2*m8) < B < A
    regular = F(101,10)/(rho*N)
    for j, p in [(7,A*A), (5,A*B), (3,B*B)]:
        assert V[j]+42 <= F(112,100)*rho**j*N
        assert p*(V[j]+42) < regular
        assert F(112,100)*9 < F(101,10)
    print('PASS marginal probabilities and collision bounds for lists of lengths 7, 5, 3')

    local = F(1,2048)
    exceptional = 121/(rho**4*N)
    assert F(11,4)*max(120/m4,22/m8) < local
    assert F(11,4)*22*A == exceptional
    assert max(exceptional,F(11,4)*22*regular) < local
    assert 2*2*(6+10)//2+2*3*(10+22)//2 == 128
    assert 16*16*10 == 2560
    assert sum(F(1,factorial(i)) for i in range(9))+F(10,9*factorial(9)) < F(11,4)
    cap = F(56,10)*w*rt(w)*rt(N)+4
    assert F(7,2)*rt(F(5,2)) < F(56,10)
    assert 4*cap < N
    ordinary_sum = F(11,4)*128*cap*regular
    exceptional_sum = 10*2560*(w+1)*exceptional
    assert ordinary_sum < F(85,100) and exceptional_sum < F(2,1000)
    assert (100*local+F(85,100)+F(2,1000))/(1-local) < 1
    print('PASS local, exceptional and ordinary event bounds and absorption capacity at 2^56')

def interval():
    w=46;N=2**w
    H=rt(w*N)
    assert (F(46,100)*(F(7,10)*w+F(15,10))+F(27,100))*rt(F(N+1,N)) < F(36,100)*w
    assert 8*N<2**(2*w) and 2*rt(2)<3
    assert F(36,100)**2/(4*12)==F(27,10000)
    first=(4+F(27,10000)*w)*rt(H/(F(2,5)*N))/(F(85,100)*rt(12,False))
    last=F(7,2)*w*rt(w)/rt(F(85,100)*12*rt(w*N,False),False)
    assert first+last<F(67,1000)<F(8,100)
    theta=F(15,100)
    assert 1-5*F(8,100)-theta/6>F(5,10)
    assert F(1,4)*rt(theta/F(24,100))<F(2,10)
    assert F(32,100)/F(48,100)==F(2,3)
    assert 1-F(8,100)*theta>2*F(48,100)
    h0=rt(w*N,False)
    assert 1-F(2,10)-F(2,3)-2*theta/(F(48,100)*12*h0)>5/(6*h0)
    print('PASS reserved palette and four-edge repair at 2^46')
    for w,u in ((46,F(13,1000)),(48,F(1,100)),(55,F(3,1000)),(56,F(3,1000)),(60,F(1,800)),(80,F(1,24000))):
        a=F(2,5)
        N=2**w
        # the minimum of z^2 (1-z) on [u,.6] occurs at u
        assert u**2*(1-u)*N >=192*rt(w*N),(w,u)
        assert (1-a)**2*a>=u**2*(1-u)
        print('PASS N >= 2^%d, d/N >= %s'%(w,u))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    log2_bounds();rounded();dense();interval()
    print('PASS all Round 4 numerical inequalities')
