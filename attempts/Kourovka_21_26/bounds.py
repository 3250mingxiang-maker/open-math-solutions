"""Rational arithmetic for the short-dimensional and small-order arguments.
This checks inequalities and integer cases. Structural group lemmas are in solution.md.
"""
from fractions import Fraction as F
from math import prod
from collections import Counter
from catalog import factors
import json

if not __debug__:
    raise RuntimeError("Assertions required.")

def v(n,p):
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e

def ordmod(q,p):
    assert q%p
    i=1
    while pow(q,i,p)!=1:
        i+=1
    return i

def odd_primes(q,d):
    return sorted(set().union(*(set(factors(q**j-1)) for j in range(1,d+1)))-{2})

def fail(q,d,p):
    # Bound obtained by extending to a Sylow p-subgroup of GL_d(q).
    # Here m<p, or p=3 with 3<=m<6.
    e=ordmod(q,p)
    m=d//e
    assert m<2*p
    k=(q**e-1)//(p**v(q**e-1,p))
    assert k>=2
    return F(m,q**e)+(F(1,k**(p-1)) if m>=p else 0)

def cubic(q):
    b=F(q-1,q)
    if q%4==1:
        k=(q-1)//(2**v(q-1,2))
        good=b**3*(1-F(1,k)) if k>1 else F((q-1)**2,q**3)
    else:
        k=(q+1)//(2**v(q+1,2))
        good=(1-F(1,q*q))*b*((1-F(1,k)) if k>1 else F(1,2))
    loss=sum(fail(q,3,p) for p in odd_primes(q,3))
    return good,loss

def main():
    report={}
    for q in (3,5,11,13,17,19,23,29):
        a,b=cubic(q)
        assert a>b
        report[q]=[str(a),str(b)]
        print('rank 3',q,'guarantee',a,'loss <=',b)
    assert 3**3>=F(31,2) and 3**4>=32 and 3**7>=31**2+31+1
    large=max(F(1,4)+F(3,31),F(1,16)+F(9,31))+F(4,31**2)+F(7,31**3)
    assert large<F(1,2)*F(30,31)**3
    print('rank 3 q>=31, non-Fermat:',large,'<',F(1,2)*F(30,31)**3)
    theta=F(14,25)
    assert theta**2<=F(8,25) and theta**3<=F(16,81)
    for q,d in ((3,7),(5,5)):
        ps=odd_primes(q,d)
        s=sum(fail(q,d,p) for p in ps)
        print('GL',q,d,ps,'odd loss <=',s,'<',theta**4)
        assert s<theta**4
    # A possible noncommuting pair requires 8*p^2 | |Q| for some odd p != q.
    # Enumerate exactly the parameter triples not already disposed of by rank.
    B=1080000
    poss=[]
    for q in range(3,30,2):
        if len(factors(q))!=1:
            continue
        d=6 if q==3 else 4
        while 72*q**d<B:
            for h in range(72,(B-1)//q**d+1,8):
                primes=[p for p,a in Counter(factors(h)).items() if p not in (2,q) and a>=2]
                if not primes:
                    continue
                assert h<1728 and h%8==0
                k=v(h,2)-2
                active=[p for p in odd_primes(q,d) if h%p==0]
                if q in (3,5) and k<=4:
                    low=theta**4
                    loss=sum(fail(q,d,p) for p in active)
                elif (q,d,h)==(5,4,1152):
                    # If the image has order 3, its forbidden set is one point.
                    # This row uses the independent two-character case.
                    low=F(24*16,625)
                    loss=F(2,25)
                elif (q,d)==(7,4):
                    if k<=2:
                        low=F(6,7)**2
                        loss=sum(1-F(6,7)**4*F(3,4) if p==3 else fail(q,d,p) for p in active)
                    else:
                        assert k==3 and h==288 and active==[3]
                        low=F(24,49)
                        loss=F(2,7)
                else:
                    assert (q,d,h)==(11,4,72) and active==[3]
                    low=F(10,11)
                    loss=F(1,121)
                assert low>loss,(q,d,h,k,low,loss)
                poss.append((q,d,h,2**k,str(low),str(loss)))
            d+=1
    assert 72*29**4>B
    print('parameter triples',len(poss),'by rank',sorted(Counter(t[:2] for t in poss).items()))
    print('quotient bound exceptions for q=3,5:',[t for t in poss if t[0]<=5 and t[3]>16])
    print('q=7,11:',[t for t in poss if t[0]>=7])
    with open('bounds.json','w',encoding='utf8') as f:
        json.dump({'cubic':report,'limit_exclusive':B,
                   'columns':['q','d','quotient_order','max_2_intersection','lower','loss'],
                   'cases':poss},f,indent=2)

if __name__=='__main__':
    main()
