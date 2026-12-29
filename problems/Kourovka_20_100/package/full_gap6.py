"""Independent full integer check of the short complements used in Round 6.
Index ordinary coefficients in descending degree in a monic polynomial.
A nontrivial residual must be prime here, or the verifier stops.
"""
from recheck_central import g, prime, poly
from math import gcd, factorial, prod
from time import perf_counter
from collections import Counter

def verify(top=6144):
    t=perf_counter()
    small=g.mpz(prod(i for i in range(2,16385) if prime(i)))
    assert small==g.primorial(16384)
    tests=Counter()
    powers=Counter()
    P=[g.mpz(1)]
    for d in range(1,top+1):
        # P(T) = prod_{i<=d} (T+i); P[d-j] is E_j.
        P.append(g.mpz(0))
        for h in range(d,0,-1):P[h]=P[h-1]+d*P[h]
        P[0]*=d
        assert P[-1]==1 and P[d-1]==d*(d+1)//2 and P[0]==g.fac(d)
        for j in range(2,d//2+1):
            width=2*j+(d%2)
            if width<d and 2*width>d: continue
            assert width==d or 2*width<=d
            role='short' if width<d else 'odd' if d%2 else 'even'
            tests[role]+=1
            if 2*j<d:
                other=P[j]
            else:
                A=P[-2]*P[-2]-P[-3]
                B=P[1]*P[1]-P[0]*P[2]
                other=A*(P[0]*P[j+1])**2-B*P[j-1]**2
            R=g.gcd(P[d-j],other)
            while R!=1:
                a=g.gcd(R,small)
                if a==1:break
                R//=a
            if R==1:continue
            p=int(R)
            assert 16384<p and prime(p) and p>1+d
            for u in range(3,p,2):
                if gcd(p-1,u)!=1:continue
                f=poly(d,p,u)
                if f[d-j] or f[j]:
                    powers[u]+=1
                    print('field',d,j,p,u,int(f[d-j]),int(f[j]),flush=True)
                    break
            else:raise AssertionError((d,j,p))
        if d%512==0:print('through',d,sum(tests.values()),round(perf_counter()-t,1),flush=True)
    count=sum(max(0,(d-2*(d%2))//4-1)+int(d>=4) for d in range(1,top+1))
    assert count==sum(tests.values())
    print('PASS complements',top,'tests',count,dict(tests),'exceptions',sum(powers.values()),dict(sorted(powers.items())),flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify()
