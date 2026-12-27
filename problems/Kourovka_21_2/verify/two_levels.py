"""Finite rational checks in the two-level argument. All comparisons are exact."""
from math import gcd, factorial
from collections import Counter
from pathlib import Path
import json
from sympy import primerange
from classical import row_for
from families import ALL
from simple_orders import SPORADIC
from explore import load,order,fac

LIMIT=10**60


def has(T,k):
    # The cyclotomic order k is allowed by the nondefining factors.
    if k<=2:return True
    return any(i%k==0 if i>0 else (2*i)%k==0 and i%k!=0 for i in T.indices) or (
        T.name=='3D4' and k==12)


def transport(e,m,n):
    # reduced numerator of the rational number e*m/n
    return e*m//gcd(e*m,n)


def typed_rows():
    # nu/D <= 79.5. In the unitary case this gives n<=319.
    ts=dict(ALL)
    for kind,start,end in [('L',2,160),('U',3,319),('BC',2,159),('D+',4,159),('D-',4,160)]:
        for n in range(start,end+1):
            t=row_for(kind,n)
            ts[t.name]=t
    return list(ts.values())


def double(kind,n):
    if kind=='L':return n,n-1
    if kind=='U':return tuple(2*i if i%2 else i if i%4==0 else i//2 for i in (n,n-1))
    if kind=='D-':return 2*n,2*(n-1)
    if kind=='D+':return n,2*(n-1)
    raise ValueError(kind)


def cross(kind,n,q):
    bound=(2*(q+1))**(n-1) if kind in ('L','U') else (4*(q+1))**n
    return q**(2*row_for(kind,n).nu)>256*bound**3


def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    assert 2**25>(3*25)**4 and 2*25**4>26**4
    assert json.loads(Path('classical.json').read_text('utf8'))['limit']>=LIMIT
    db,_=load(28,32)
    # Even the largest prime part of the possible sporadic or Tits extension
    # is too small for the defining part of S in the range of interest.
    maxpart=max(p**a for g in SPORADIC+["2F4(2)'"] for p,a in fac(2*order(db[g])).items())
    assert maxpart**5*4<LIMIT**2
    ts=typed_rows()
    assert all(4*t.nu%t.D==0 for t in ts)
    stats=Counter()
    for kind in ('L','U','D-','D+'):
        for n in range(4,160):
            if kind=='D+' and n%2==0:continue
            stats['parameters']+=1
            S=row_for(kind,n)
            I=double(kind,n)
            assert min(I)>=3 and max(I)==S.D and S.D>=4
            assert I[0]*I[1]//gcd(*I)==2*S.nu
            assert all(has(S,i) for i in I)
            # All exceptions to Zsigmondy here have p=2 and f*i=6.
            for i in set(I):
                if 6%i==0:assert S.size(2**(6//i))<=LIMIT
            if kind=='L' and 6%n==0:assert S.size(2**(12//n))<=LIMIT
            # The comparison in cross increases with q, after dividing by
            # the cube of the bound. All smaller q have already been checked.
            q=2
            while not cross(kind,n,q):
                assert S.size(q)<=LIMIT,(kind,n,q)
                q+=1
            # If g=f*nu-b*nu' > 0 then p^(fD) <= (3*fD)^4.
            # This bounds fD by 24. Since fD>=4, p<=12.
            for f in range(1,24//S.D+1):
                d=f*S.D
                for p in primerange(2,13):
                    q=p**f
                    if p**d>(3*d)**4 or S.size(q)<=LIMIT:continue
                    stats['strict_inputs']+=1
                    for t in ts:
                        if d%t.D:continue
                        b=d//t.D
                        g=f*S.nu-b*t.nu
                        assert g<=0 or p**g>6*b,(kind,n,q,t.name)
            # Now fD=bD' and nu/D=nu'/D'.
            remaining=[]
            for T in ts:
                if T.nu*S.D!=S.nu*T.D:continue
                stats['equal_ratio']+=1
                if any(e*T.D>=S.D and not has(T,transport(e,T.D,S.D)) for e in I):continue
                b0=S.D//gcd(S.D,T.D)
                if any(has(T,j) and b0*j>6 and not has(S,transport(j,S.D,T.D))
                       for j in range(3,T.D+1)):continue
                remaining.append(T.name)
            expect=[S.name]
            if kind=='L':expect.append('D-'+str(n))
            if kind=='D-':expect.append('L'+str(n))
            if kind=='U' and n==4:expect.append('L3')
            assert sorted(remaining)==sorted(expect),(S.name,remaining)
            stats['remaining']+=len(remaining)
    print('Two-level checks:',dict(stats))
    print('Maximum prime power in twice a sporadic or Tits order:',maxpart)
    print('Remaining distinct rows: L_n / D-_n in either direction, U4 / L3.')
    Path('two_levels.json').write_text(json.dumps(dict(stats=stats,maxpart=maxpart),indent=2),encoding='utf8')


if __name__=='__main__':main()
