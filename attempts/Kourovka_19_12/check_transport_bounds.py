"""Exact rational checks for the finite arithmetic in linear_transport.md.
The reductions to these inequalities are mathematical arguments in the note.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
from math import prod

def P(q, d=1):
    # upper bound for product starting at d by a finite product and a union bound
    f = max(d, 16)
    return prod(F(q**j,q**j-1) for j in range(d,f)) / (1-F(q, (q-1)*q**f))

def part():
    p=[1]+[0]*24
    for i in range(1,len(p)):
        for j in range(i,len(p)):
            p[j] += p[j-i]
    assert P(2)<F(7,2) and P(3)<F(179,100)
    assert P(3)-sum(F(p[i],3**i) for i in range(5)) < F(57,1000)
    assert P(3)-sum(F(p[i],3**i) for i in range(6)) < F(29,1000)
    assert P(3)+F(29,1000)<2
    for J in range(1,12):
        assert sum(F(min(2,1+t//(J-t))*p[t],3**t) for t in range(J)) <= 2
    # extra repetitions among the leading degrees m>=6
    E=1+F(729,728)*F(1,486)
    assert E*P(3,2)<F(6,5) and E*P(3,3)<F(107,100)
    print("Partition products, tails, and determinant counts passed")

def condensation(q,r):
    # One term per possible descending length list and next degree.
    out=Counter()
    rows=0
    for j in range(1,2*r):
        marks=1 if j==1 else (q-1)*q**(j-2)
        for ds in cwr(range(max(2,j),2*r),r):
            m=ds[-1]
            num=1 if m==j else (q-1 if m==ds[-2] else 1)*q**(m-j-1)
            L=sum(ds)
            out[L+j] += F(num*marks, (q-1)*q**(L-r-1))
            rows+=1
    peak=max(out.values())
    print("q",q,"r",r,"lists",rows,"max",peak,"at",sorted(b for b in out if out[b]==peak))
    return out

def arithmetic():
    # Total deficits in the logarithmic derivative of the rough-polynomial series.
    # i>=5 over 2. Sum by subfield degree.
    assert F(1,8)+F(1,12)+F(8,7)*F(1,4)+F(5,32)<1
    # i>=4 over 2, only needed when d=3. i>=3 and i>=2 over q>=3.
    assert F(1,4)+F(1,3)+F(8,7)*F(1,4)+F(4,16)<2
    assert F(1,2)+F(3,16)+F(2,9)<1
    assert F(1,6)+F(3,16)+5*(F(1,3)+6)/81<1
    assert F(1,8)+F(1,12)+F(8,7)*F(1,4)+9*(F(1,2)+10)/256<1
    assert F(1,4)+F(1,3)+F(8,7)*F(1,4)+7*(F(1,2)+9)/64<2
    # Powers-of-two loads, d>=3. When T has no linear tail, only the
    # merger matters. With d=3 this bound applies to the irreducible tail.
    def merge(d,r):
        return F(7,2**d) * F(1,2**(r*d)) / (1-F(1,2**d))
    assert 9*merge(3,3) < F(1,50)
    # Sum over a possible chain of d's. Bounding the tail by ALL integers
    # is deliberately used only after the first two terms.
    def tail2(k):
        # sum_{i>=k} (2i+2) 2^{1-i}/(1-2^{1-i})
        return F(8*(k+2),2**k)/(1-F(2,2**k))
    def basic(d):
        return F(2*d+2,2**(d if d<6 else d-1))/(1-F(2,2**d))
    def from_d(d):
        return basic(d)+basic(2*d+1)+tail2(4*d+3)
    assert from_d(4)<F(4,5)
    assert max(from_d(5),from_d(6))<F(1,2)
    assert 9*merge(3,3)+from_d(7)<F(1,2)
    assert 10*(F(1,32)+F(1,112)+merge(4,4))+from_d(9)<F(1,2)
    # r=3, D away from 1 is one irreducible cubic, unless D is real.
    def special(d):
        return (2*d+2)*(F(1,2**(d+2))/(1-F(2,2**d))+merge(d,3))
    assert special(4)+from_d(9)<F(3,10)
    assert 9*merge(3,3)+special(7)+from_d(15)<F(3,10)
    caps2={3:F(3,10),4:F(1,2),5:F(1,2),6:F(4,5)}
    for r,cap in caps2.items():
        assert cap+max(condensation(2,r).values()) < 1
    assert F(4,5)+F(7,2)*F(1,64)*(1+F(64,63)) < 1
    # Fields q>=3. Charges are bounds on all such fields.
    def charge(d):
        if d==1: return 4*(F(2,27)+F(57,1000))
        if d==2: return F(4,5)
        return F((2*d+2)*107,100*3**(d if d<=5 else d-1))
    def tail3(k):
        # sum_{i>=k} (2i+2) * 1.07 * 3^{1-i}
        return F(107,100)*F(9*(2*k+3),2*3**k)
    assert charge(1)+charge(3)+charge(7)+tail3(15)<F(87,100)
    assert charge(2)+max(charge(5),charge(6))+tail3(11)<F(87,100)
    assert charge(3)+tail3(7)<F(87,100)
    # Nonlinear tail. For d>=6 count the entire subtree, including
    # the possible leaf with top equal to the first polynomial of its tail.
    for d in range(2,6):
        assert F((2*d+2)*d*29,1000*3**(d-1)) < charge(d)
    low=F(29,1000)*sum(F((2*d+2)*d,3**(d-1)) for d in range(2,6))
    high=F(107,100)*(F(6*14,3**5)+2*F(13*28,3**12))
    assert low+high<F(13,20)
    for r in (3,4):
        out=condensation(3,r)
        for b,c in out.items():
            D=b-2*r
            if D<=2: high=max(charge(1),charge(2))
            elif D<=4: high=max(charge(1)+charge(3),charge(2))
            else: high=F(87,100)
            assert high+c<1,(r,b,high,c)
    assert F(87,100)+F(179,100)*F(1,81)*(1+F(81,80))<1
    print("All rough-polynomial, merger, high-subtree and combined budgets passed")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    part()
    arithmetic()
