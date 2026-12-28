"""Finite checks for the selected odd-prime groups in §§60–66."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from pathlib import Path
import json


def degree_bounds():
    u = 5
    assert 1+F(1,u)+F(2,3*u) == F(4,3)
    assert F(4*5**3,3*25**2)<F(1,2)
    assert 6**3<5*5**3
    assert F(4*8,3*343)<F(1,2)
    assert 3*24**2>4*20**2
    assert F(3*24**3,4)>1+F(25,6)+25**2+25+F(32*25**2,3)
    costs=[]
    for v,U in [(5,8),(7,16),(9,128)]:
        a = F(1,25**(v-1)) + F(2*U,25**((v+2)//3)) + F(4*U,3*25**((v-1)//2))
        assert a < F(11,24)*F(4,5)**v
        costs.append([v,U,str(a)])
    for v,pref in [(9,1),(11,F(11,24))]:
        assert (pref*F(4,5)**v)**3*25**v > (F(21,10)*v**3)**3
    assert 2+F(4,75)+F(1,25**5)<F(21,10)
    assert ((F(10,9)**3*F(5,4))**3)<8<25

    # Formula (77), including the small ℓ=3 and f=6 checks.
    rows=[]
    for q,l,order in [(7,3,16),(7,4,2**7),(11,4,(8*12//3)**2//2),
                      (3,6,8*4//2)]:
        margin=q**l-q-(2*order+4)*(q+1)
        assert margin>0
        rows.append([q,l,order,margin])
    assert 3**6>8*4 and 11**2>8*12//3

    # Costs of (67), before adding twice (74).
    a=F(2+14,7**6)+F(32,3*7**6)+F(32+81,7**3)+F(56,7**5)
    b=5*F(3,49)**5+4*F(3,7)**5+3*F(3,4)**5+4*F(3,18)**5
    c=5*F(2,9)**15+4*F(2,3)**15+3*F(6,7)**15
    assert max(a,b,c)<F(4,5)
    for v,Q,U in [(3,343,8),(5,343,125),(7,343,343),(9,25,729)]:
        assert F(8*U,3*Q**((v-1)//2))<F(1,5)
    # Formula (78) minus (79) at seven. Keep six times the difference.
    gaps=[]
    for v in range(5,41,2):
        p=next(k for k in range(3,v+1,2) if v%k==0)
        h,w=0,v
        while w%p==0:
            w//=p
            h+=1
        if w!=1:
            continue
        n=prod(p**(2*k)-1 for k in range(1,h+1))
        U=n&-n
        I=1 if h==1 else (11 if v==9 else U)
        left=F(1,3)*6**v*F(3,4)**((v-1)//2)
        right=1+F(7,6)+I*(6**(2*v//3)+6**(v//2))+4*U
        delta=6*(left-right)
        assert delta>0 and delta.denominator==1
        gaps.append([v,U,I,delta.numerator])
    assert len(gaps)==13
    assert 2**6*27**120>3**6*41**18*6**164
    assert 27**3*41**18>42**18*6**4
    for q,extra in [(13,F(16*(13-1),3)),(49,F(32*49**2,3))]:
        assert F(3*(q-3)*(q-1)**2,8)>1+F(q,6)+q*q+q+extra
    z=24**3*(8**2-1)//8**2
    loss=1+F(25,6)+25*26+4*6*125+2*2*8*8
    assert loss<z*F(11,24)==6237
    assert all(F(343,k)+2*k<106 for k in [4,8,16])
    assert 5**3-4*27-1==16
    return dict(semilinear_costs=costs,pair_gaps=rows,six_gaps=gaps,
                regular_25=z,loss_25=str(loss))


def sign_pairs():
    # At seven use one representative of each nonzero ± pair. The 3-label
    # is the cubic power. Shifted regularity requires two different labels.
    V=list(product(range(7),repeat=3))
    def good(x):
        lab={pow(a,3,7) for a in x}
        return lab=={1,6}
    def count(t):
        def shift(x,s):
            return tuple((a+s*b)%7 for a,b in zip(t,x))
        return sum(good(shift(x,1)) and good(shift(x,-1)) for x in V
                   if x<tuple((-a)%7 for a in x))
    assert sum(map(good,V))==162
    table=Counter(count(t) for t in V)
    assert min(table)>=8 and sum(table.values())==343
    return sorted(table.items())


def semilinear_labels():
    # In the binary field tower the scalar quotients have the listed orders.
    out=[]
    for p,hmax in [(3,4),(7,2),(31,1),(127,1)]:
        k=1
        for h in range(1,hmax+1):
            m=(p+1)**(p**(h-1))
            size,rem=divmod(m**p-1,p**(h+1))
            assert not rem and size%p
            assert size >= (2*p+1)*k and gcd(m-1,size)==k
            n= (size-k)//(p**h)
            assert n>=2 and n*p**h==size-k
            out.append([p,h,n])
            k=size
    return out

def complementary():
    # Stabilizers in the wreath action, with a joint action on two columns.
    # The label of a nonzero row of a pair is its scalar orbit, computed
    # using the first nonzero entry (a power of a generator).
    def check(p,h):
        def patterns(k):
            if k==1:
                return ((None,)+(0,)*(p-1),(0,)*p)
            x,y=patterns(k-1)
            return (x+y*(p-1),y+x*(p-1))
        def solve(mat):
            if len(mat)==1:
                v=mat[0]
                first=next((i for i,x in enumerate(v) if x is not None),None)
                if first is None:
                    return ((-1,)*len(v),1)
                e=v[first]
                return (tuple(-1 if x is None else (x+(e if i!=first else -e))%p
                              for i,x in enumerate(v)),0)
            k=len(mat)//p
            kids=[solve(mat[i:i+k]) for i in range(0,len(mat),k)]
            word=tuple(x[0] for x in kids)
            rot={word[j:]+word[:j] for j in range(p)}
            assert len(rot) in (1,p)
            # A rotation in a stabilizer occurs only in a base p-tuple
            # without zeros, so it cannot act on scalar stabilizers.
            if len(rot)==1:
                assert len(mat)==p and all(not s for _,s in kids)
            return min(rot),sum(x[1] for x in kids)+(len(rot)==1)
        a,b=patterns(h)
        x,s=solve(list(zip(a)))
        y,t=solve(list(zip(b)))
        _,u=solve(list(zip(a,b)))
        assert x!=y and s==t==p**(h-1) and u==0
        return [p,h,s,t,u]
    return [check(p,h) for p,hs in [(3,5),(7,3),(31,2)] for h in range(1,hs+1)]


def quotient_lists():
    # T=C7 wr C7. The smaller group D rotates each of seven blocks,
    # whereas T also permutes them. Sign rows are generated by the
    # translates of a seven-letter binary simplex word, per block.
    def rank(strings):
        pivots={}
        for mask in strings:
            while mask:
                bit=mask&-mask
                if bit in pivots:
                    mask^=pivots[bit]
                else:
                    pivots[bit]=mask
                    break
        return len(pivots)
    def shift(x,j):
        return ((x<<j)|(x>>(7-j)))&127
    signs=[shift(0b0010111,j)<<(7*i) for i,j in product(range(7),repeat=2)]
    assert all((x&y).bit_count()%2==0 for x,y in product(signs,repeat=2))
    constants=[127<<(7*i) for i in range(7)]
    rows=signs+constants
    assert rank(signs)==21 and rank(rows)==28
    # Check every local list selection on a seven-point block. The same
    # independence test works for arbitrary assignments on the other blocks.
    lists=[[j] for j in range(1,7)]
    lists+=[[i,j] for i,j in product([0,1,6],range(2,6))]
    for L in lists:
        assert rank(rows+[1<<i for i in L])==28+len(L)
    # Projective base on a plane over F3 with all sixteen group elements
    # represented by a semilinear group on F9=F3[i].
    def col(a,b,s,x,y):
        return ((a*x-b*s*y)%3,(b*x+a*s*y)%3)
    small=[]
    for a,b,s in product(range(3),range(3),(1,-1)):
        if a==b==0:
            continue
        fixed=[]
        for x,y in [(1,0),(0,1),(1,1)]:
            u,v=col(a,b,s,x,y)
            fixed.append((u*y-v*x)%3==0)
        small.append(fixed)
        assert all(fixed)==(s==1 and b==0)
    assert len(small)==16
    return dict(quotient=49-rank(rows),good_lists=len(lists),
                scalar_counts=[sum(all(f[:k]) for f in small) for k in (1,2,3)])


def main():
    data=dict(bounds=degree_bounds(),seven=sign_pairs(),labels=semilinear_labels(),
              patterns=complementary(),smaller_orbits=quotient_lists())
    Path("refined.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("Refinement checks",data)


if __name__=="__main__":
    main()
