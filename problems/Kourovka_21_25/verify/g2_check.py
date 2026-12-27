"""G2 diagonal upper bounds. All fractions here are exact."""
from fractions import Fraction as F
from small_profiles import factor, part

def order(q):
    return q**6*(q**6-1)*(q**2-1)

def y(q,r):
    if r==3:
        t=q-1 if q%3==1 else q+1
        a=part(t,3)
        return 16 if a==3 else 4*(t//a)**2
    if (q*q-1)%r==0:
        t=q-1 if (q-1)%r==0 else q+1
        return 12*(t//part(t,r))**2
    u,=[t for t in (q*q+q+1,q*q-q+1) if t%r==0]
    return 6*(u//part(u,r))

def small(q):
    g=order(q)
    par=q**6*(q-1)*(q**2-1)
    aa=q*q*(q*q-1)**2
    A=[2*q**3*(q**3+t)*(q*q-1) for t in (-1,1)]
    E={3:[1344,1092,1512],4:[order(2),1092,604800],5:[1344,order(2),1092,504]}
    M=[par,par,aa]+A*(2 if q==3 else 1)+E[q]
    for r in sorted(factor(g)):
        if r==2 or q%r==0:continue
        R=part(g,r)
        c=y(q,r)
        val=F(c*c*sum(m for m in M if m%R==0),g)
        print('q',q,'r',r,'Sylow order',R,'Y <=',c,'sum <=',val)
        assert val<1
        worst={3:F(335,1404),4:F(79173,83200),5:F(82611,1937500)}[q]
        assert val==worst if r==7 else val<worst
        if q==5 and r==3:assert val==F(16256,484375)
    assert order(q)%7==0

def run():
    for q in (3,4,5):small(q)
    q=7
    K=1344+504+1092+12096+175560
    assert 6*(q*q+q+1)<=7*q*q and 12*(q+1)**2<=25*q*q
    B=F(q**4*(2*q**9+9*q**8+2*q**7+2*q**6+q**3+K),order(q))
    assert B<F(1,2)
    print('Uniform bound starting at q = 7:',B,'< 1/2')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    run()
