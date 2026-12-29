"""Rational checks for Sections 25--29.  No floating point in any test."""
from fractions import Fraction as Q
from math import factorial, isqrt, ceil
from thresholds4 import rt

N0 = 2**22
D0 = 6146
ln2 = Q('.694')
eps = Q('.00391')

def exp_lo(x):
    return sum(x**i/factorial(i) for i in range(24))

def exp_hi(x):
    assert 0 <= x < 2
    return exp_lo(x) + x**24/factorial(24)/(1-x/25)

def basics():
    assert exp_lo(ln2)>2
    assert 1-(Q(22,7)/32)**2/2>Q('.995')
    assert 1-(Q(22,7)/64)**2/2>Q('.998')
    # B' has one point removed from [n], even when it is the longer interval.
    assert (rt(N0+1)*(Q('.46')*(22*ln2+Q('1.5'))+Q('.27'))+1)/N0 < eps
    print('PASS log, angle, interval Fourier bound at 2^22')

def small_q():
    for l,h,w,k,t,lam in [
        ('0','.0001',56,7,'.037','.525'),
        ('.0001','.025',26,9,'.021','.527'),
        ('.025','.045',18,9,'.018','.570')]:
        l,h,t,lam=map(Q,(l,h,t,lam))
        if l:
            assert D0/l<=2**w
        x=(k+1)*t
        E=t*exp_hi(2*x)*k*(3*k+1)/D0
        M=(exp_hi(x)+1/exp_lo(x))/2 + h*(exp_hi(3*x)-1)
        assert E<1
        # Replace log(M/(1-E)) by its proposed positive upper bound.
        bound=(lam*Q('.995')-Q(1,k)-t/2-(w+5)*ln2/(t*D0))*k*t
        assert bound>0 and exp_lo(bound)*(1-E)>M
        print('PASS sparse palette q <=',h,'lambda <',lam,'k',k,'t',t)

def large_q():
    k=25
    # q, a=1-q, chi sum normalized by D=qN. Use the lower endpoint
    # for q in all denominators and the upper one in a*q.
    for j in range(45,370):
        l,h=Q(j,1000),Q(j+1,1000)
        B=h*(1-h)+(1-l)/k+2*eps+(3*k+1)/(l*N0)
        loss=(2*k+1)*rt(2*(22+6)*ln2/(k*l*N0))
        assert (B+loss)/(1-h*(1-h))<Q('.4155')*Q('.998'), (j,B,loss)
    print('PASS larger palettes, 325 intervals of q from .045 to .37, lambda < .4155')

def check_cut(a,lam,l,u,bound,scale=1000):
    # x=|S|/m, s=a*x.  Bound each factor of the radicand separately.
    assert l*scale == int(l*scale) and u*scale == int(u*scale)
    for i in range(int(l*scale),int(u*scale)):
        x,y=Q(i,scale),Q(i+1,scale)
        z=a*(1-y)-bound
        rad=(1-a*x)*(1-x)*(1-a+a*y)/x
        assert z>0 and z*z>lam*lam*rad,(a,lam,x,bound,float(a*(1-y)-lam*rt(rad)))

def reach():
    # a, lambda, deletion threshold, L0, log2 bound, growth by stages
    cases=[
        ('.9999','.525','.040',190,56,['.431','.320','.277','.235']),
        ('.975','.527','.090',100,26,['.337','.290','.250','.210']),
        ('.955','.570','.108',100,18,['.241','.220','.200','.170'])]
    for a,lam,r,L,w,hs in cases:
        a,lam,r=map(Q,(a,lam,r))
        assert (1-4*r)*a>Q(1,2)
        # L=floor(L0*T) for T=D/D0 in the last two rows. The
        # first row uses T=1, with D>=D0. Budget ceiling slack below.
        f=Q(4*L+6,D0)
        v=Q(2*L+7,D0)
        ends=[r,2*r,Q('.3'),Q('.4'),Q('.501')]
        steps=[]
        for i,b in enumerate(map(Q,hs)):
            x,y=ends[i:i+2]
            check_cut(a,lam,x,y,b)
            rate=(b-f-v)/(1-f)
            assert rate>0
            # For T>=1, the first stage beats 2^(w*T) from one point.
            goal=2**w if i==0 else y/x
            k=1
            while (1+rate)**k<=goal:
                k+=1
            steps.append(k)
        assert sum(steps)+1<=L,steps
        print('PASS two owners a >=',a,'lambda',lam,'L0',L,'steps',steps)
    lam=Q('.4155')
    check_cut(Q('.70'),lam,Q('.24'),Q('.501'),Q('.067'))
    for a,q,b in [('.65','.30','.027'),('.63','.35','.0164')]:
        a,q,b=map(Q,(a,q,b))
        check_cut(a,lam,Q('.31'),Q('.62'),b,10000)
        assert a*Q('.66')-lam*(1-a*Q('.34'))-eps/rt(q*Q('.17'),False)>b
    # Both directions start from ceil(N/6000) one-edge paths using distinct
    # colors. Apart from the two batches the cost is at most 10L+15.
    for q,h,L in [(Q('.045'),Q('.067'),320),(Q('.3'),Q('.027'),520),(Q('.35'),Q('.0164'),1120)]:
        rate=h-(Q(10*L+17,N0)+Q(2,6000))/q
        assert rate>0 and (1+rate)**(L-1)>Q('.501')*(1-q)*6000
        assert (h-rate)*q > Q(1,6000)+Q(1,N0)
        print('PASS three owners q >=',q,'cut',h,'steps per direction',L)

def directed():
    for lo,top,z,z2,gamma,L1,L2,c1,c2,e1,e2 in [
        ('.399','.55','.767','.600','.016',23,23,'.153','.144','.054','.054'),
        ('.55','.60','.799','.610','.012',25,33,'.144','.111','.039','.040'),
        ('.60','.62','.804','.610','.009',30,42,'.126','.093','.036','.037'),
        ('.62','.63','.820','.607','.009',34,63,'.123','.069','.03482','.03552')]:
        lo,top,z,z2,gamma,c1,c2,e1,e2=map(Q,(lo,top,z,z2,gamma,c1,c2,e1,e2))
        m=lo*N0
        V=eps**2/(4*lo**3)
        assert V < gamma**2*Q('.34')
        assert (1-z2*(1+top)-gamma)*m>26
        assert (1-z2-Q('.34')-Q(1,21))*m>2
        for j,(z0,z1,L,c,e,C) in enumerate([
            (1,z,L1,c1,e1,3*(1+L2+L1*L2)),(z,z2,L2,c2,e2,3*(1+L2))],1):
            d=z1-top*z0-e
            b=d-c*z1
            assert b>0 and e**3>3*(1-c)*V and e/(1-c)<z1
            # h=floor((b*m-1)/(1-c))-2C. The square root upper
            # bound uses b/(1-c). Worst endpoint is m=lo*2^22.
            H=b/(1-c)
            assert 0<H<1 and c<Q(1,2)
            h=H*m-2*C-3
            loss=2*C+3*L+8+2*rt(H*m)
            assert h>1 and h>rt(H*m)+1
            assert c*(h-1-(1-c)**(L-2)*(z1*m+1))>loss
            print('PASS directed a <=',top,'level',j,'L',L,'C',C,'margin >',
                  int(c*(h-1-(1-c)**(L-2)*(z1*m+1))-loss))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    basics()
    small_q()
    large_q()
    reach()
    directed()
    print('PASS all Round 5 numerical inequalities')

