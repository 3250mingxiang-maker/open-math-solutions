"""Exact tests for §§40–42, including an actual rank-nine 3-core.

The ternary-tree test uses packed binary columns (at most 16 bits),
counts all 16 masks of the four variables and recovers the rank from
the kernel size. No floating-point rank operations are used.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path
import json
import numpy as np


def multiply(x, y):
    return tuple(x[i] for i in y)


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


def translate(x, t):
    return multiply(multiply(x,t),inverse(x))


def tetrahedron():
    # Block action on twelve scalar characters.
    a4=[x for x in permutations(range(4))
        if sum(x[i]>x[j] for i in range(4) for j in range(i+1,4))%2==0]
    c3=[x for x in a4 if x[3]==3]
    v4=[x for x in a4 if multiply(x,x)==tuple(range(4))]
    def extent(x,tops):
        return {tuple(((j//4+t)%3)*4+y[j//4][j%4] for j in range(12))
                for y in product(x,repeat=3) for t in tops}
    y=extent(a4,range(3))
    u=extent(c3,range(3))
    v=extent(v4,[0])
    assert len(y)==5184 and len(u)==81 and len(v)==64
    assert {multiply(x,z) for z in u for x in v}==y
    assert {j for j in range(12) if all(t[j]==j for t in y if t[0]==0)}=={0}
    assert {t[0] for t in y}==set(range(12))
    intersections=Counter(frozenset(u & {translate(x,t) for t in u}) for x in v)
    # V4^3 supplies one representative for every Sylow coset.
    assert sum(intersections.values())==len(v)
    minima={s for s in intersections if all(not t<s for t in intersections)}
    assert len(minima)==12 and all(len(s)==3 for s in minima)
    generated={tuple(range(12))}
    while True:
        more={multiply(x,a) for x in generated for h in minima for a in h}
        if more==generated:
            break
        generated=more
    assert generated==u
    top=Counter(max(sum(i!=j for i,j in enumerate(t)) for t in h) for h in minima)
    assert top=={3:3,12:9}
    # Normal closure in the actual twelve-letter action.
    generated={multiply(x,inverse(translate(vv,x))) for vv in v for x in u}
    assert generated<=v
    while True:
        more=generated | {multiply(x,z) for x in generated for z in generated}
        if len(more)==len(generated):
            break
        generated=more
    assert generated==v
    # Characters of the sum-zero subgroup and 2-freeness of one vector.
    vec=(1,1,1,0)*3
    assert sum(all((a*vec[t[i]]-vec[i])%3==0 for i in range(12))
               for a in [-1,1] for t in v)==1
    h=[x for x in product(range(3),repeat=4) if sum(x)%3==0]
    assert len(h)==27
    assert len({tuple(a*x[i]%3 for x in h) for a in [-1,1] for i in range(4)})==8
    # For the common scalars use matrices w.r.t. 1,w, with w^2+w+1=0.
    def m(a,b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%5
                     for i in range(2) for j in range(2))
    one=(1,0,0,1)
    w=(0,1,4,4)
    s=(1,0,4,4)
    c=(3,1,4,2)
    def pw(b,n):
        a=one
        for _ in range(n):
            a=m(a,b)
        return a
    assert pw(w,3)==one!=w and pw(s,2)==one!=s
    assert pw(c,8)==one!=pw(c,4)
    for t in [c,w]:
        assert m(m(s,t),s)==pw(t,5)
    assert len({m(m(pw(w,i),pw(c,j)),pw(s,k))
                for i,j,k in product(range(3),range(8),range(2))})==48

    # The word P-action is scalar, with exponent sum zero on each 4-block.
    # At most one zero per 4-block is allowed.
    count=Counter()
    for word in product(range(-1,8),repeat=4):
        # -1 is the zero scalar class. Otherwise there are 3 lifts.
        z=word.count(-1)
        if z>1:
            continue
        n=3**(4-z)
        count["block"]+=n
        if word[0]==word[1]==word[2]:
            count["one"]+=n
        # Three blocks translated around a cycle. At full support the
        # three products must agree. One zero removes that condition.
        count["cycle"]+=n**3//(9 if z==0 else 1)
    b=count["block"]
    good=[(b-count["one"])*b*b, b**3-count["cycle"]]
    assert min(good)>1 and max(good)<5**24
    order=3**9*16*len(y)
    hist=Counter()
    for t,n in intersections.items():
        hist[3**9*len(t)]+=16*n
    assert sum(hist.values())==1024
    return dict(order=order,affine=order*5**24,three_cosets=sorted(hist.items()),
                projections=sorted(top.items()),good=good,
                two_core=8,three_core=3**9)


def matchings(indices):
    if not indices:
        yield ()
    else:
        for j in range(1,len(indices)):
            for m in matchings(indices[1:j]+indices[j+1:]):
                yield ((indices[0],indices[j]),)+m


def ranks():
    # One fixed leaf at 8. The other eight leaves are all paired.
    # The three possible nonzero differences in F_2^2 are 1, 2, 3.
    def leaf(i,d):
        b,j=divmod(i,3)
        def nibble(j):
            return (1,4,5)[j]*d
        return (nibble(j)<<(4*b)) ^ (nibble(b)<<12)
    z=np.array([[leaf(i,x) for i,x in enumerate(d)]
                for d in product([1,2,3],repeat=8)],dtype=np.uint16)
    masks=[sum(15<<(4*i) for i in range(4) if s>>i&1) for s in range(1,16)]
    widths=np.array([n.bit_count() for n in range(1,16)])
    matrix=np.zeros((4,5),dtype=np.int64)
    for links in matchings(tuple(range(8))):
        # Row j is the j-th sum of packed columns in each of 3^8 instances.
        values=np.zeros((16,len(z)),dtype=np.uint16)
        for i,(a,b) in enumerate(links):
            values[1<<i:2<<i]=values[:1<<i] ^ (z[:,a]^z[:,b])
        for bits,n in zip(masks,widths,strict=True):
            sizes=np.count_nonzero((values&bits)==0,axis=0)
            assert np.all((sizes&(sizes-1))==0) and sizes.max()<=1<<(4-int(n))
            hist=np.bincount(sizes,minlength=17)
            matrix[n-1]+=hist[[16,8,4,2,1]]
    assert matrix.sum()==15*105*3**8
    assert all(matrix[i].sum()==[4,6,4,1][i]*105*3**8 for i in range(4))
    return matrix.tolist()


def bounds():
    assert factorial(12) & -factorial(12)==1024
    assert 7+1024*7**5<7**12
    c=Fraction(4096+365,5**6)+Fraction(1,5**23)
    assert c<1
    h=Fraction(3,4)*Fraction(49,50)-Fraction(3,8)*(1+Fraction(1,49))-Fraction(2,343**2)
    assert h>0
    q,m=11,5
    a=256*4**m*q
    loss=Fraction(512,q**m)+Fraction(a+122,q**(2*m))+Fraction(a,q**(3*m))
    assert loss<Fraction(1,2)
    assert q**(7*m)>6*q*a and q**(8*m)-q>(2*q*a+4)*(q+1)
    assert 3**49*12089663946752>5**36*5184
    assert 7**3>=3**3 and 50*3<=7**3
    dims={p:[n for n in range(1,65)
             if n%(p*p)==0 or n%(p*(p+1))==0 or n%2**((e*p+1)//2)==0]
          for e,p in [(2,3),(3,7),(5,31)]}
    assert all(not set(ns)&{25,26,28,29,30,31} for ns in dims.values())
    assert min(dims[3])==8 and min(dims[7])==49 and not dims[31]
    return dict(tensor=str(c),field_slack=str(h),dimensions=dims,
                joint_loss=str(loss))


def main():
    data=dict(examples=tetrahedron(),ternary=ranks(),bounds=bounds())
    Path("linked.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("Linked choices",data)


if __name__=="__main__":
    main()
