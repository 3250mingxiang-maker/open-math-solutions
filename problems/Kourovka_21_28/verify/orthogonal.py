"""Rational inequalities used for orthogonal groups of rank at least 20."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from functools import cache
from explore import divisors
from classical import no_one, TARGET
from linear import primes

C = F(5,7)
N = 512
TAIL = F(16,2**16)


@cache
def split(j,k,q=2):
    return sum(F(q**d,q**j-1) for d in divisors(j) if d<=k)


def induction(n,k):
    s=F(k)
    for j in range(k+1,n+1):
        e=split(j,k)
        m=n-j
        s += min(1,e) if m<k else 1 if m<=k+1 else C+(1-C)*e
    return s/n


@cache
def longest(n,k):
    """Probability that the largest cycle in S_n has length at most k."""
    if n==0:
        return F(1)
    return sum(longest(n-j,k) for j in range(1,min(n,k)+1))/n


@cache
def envelope(j,k):
    if j>=44:
        return F(16,2**22)
    d=min(k,j-1)
    return min(F(1),max(F(j==1),2*split(j,d,2),4*split(j,d,3),envelope(j+1,k)))


@cache
def loss(n,k):
    return (envelope(44,k)+sum((envelope(j,k)-envelope(j+1,k))*longest(n,j)
                                 for j in range(1,44)))


@cache
def recursive(n,k):
    if n<k:
        return F(0)
    k=min(k,n-k)
    if k<=1:
        return F(1)
    y=F(k)
    for j in range(k+1,n+1):
        v=recursive(n-j,k)
        y+=min(1,v+(1-v)*split(j,k))
    return y/n


def quad_ext(n):
    # For n <= 22 use j > n/5, then j > n/6.
    J=[j for j in range(3,n,2) if j*(5 if n<=22 else 6)>n]
    first=sum(F(1,2*j+1)*(1-sum(F(1,i*j) for i in range(1,n//j))) for j in J)
    second=sum(F(1+int(i+j==n),4*i*j) for i in J for j in J if i<j and i+j<=n and j%i)
    return first-second


def odd_ext(n,D,b):
    return sum((F(2,2*j+1) if j%2 else F(1,j+1))*
               (F(1,2) if b==3 and 3*j<=D else 1)
               for j in range(n//2+1,n) if j%b and j!=b-1)


def intermediate():
    print("longest cycle loss, ceilings in millionths",
          [(n,k,int(loss(n,k)*10**6)+1) for n,k in [(19,1),(32,44)]])
    assert loss(19,1)<F(9,1000) and loss(32,44)<F(11,1000)
    assert 1-C-F(11,1000)>TARGET
    hit,n,k=max((recursive(n,k)+loss(n,k),n,k) for n in range(20,32)
                 for k in range(2,n//2+1))
    print("20..31 maximum hit ceiling in millionths",int(hit*10**6)+1,n,k)
    assert 1-hit>TARGET
    for q in (2,3,4,5,7,8,9):
        v=min(no_one("Sp",q,1,48)[19:])
        assert v>(F(238,1000) if q==2 else F(293,1000))
    eps=F(9,1000)
    assert min(F(293,1000)-eps,F(3,2)*(F(238,1000)-eps),F(1,3)-eps,
               (F(23767,58240)-eps)*F(5,6),(1-F(10,24)-eps)/2)>TARGET
    neg=min((sum((1-F(3,4*j+2))/(2*j) for j in range(n//2+1,n)),n)
            for n in range(20,N))
    print("negative cycles",neg)
    P=primes(2*N)
    odd=min((odd_ext(n,D,b),n,D,b) for n in range(20,N) for D in (2*n,2*n+1)
            for b in P if 2<b<D and D%b==0)
    print("odd extension",odd)
    quad=min((quad_ext(n),n) for n in range(20,N))
    print("quadratic extension",quad)
    assert min(neg[0],odd[0],quad[0])>TARGET


def main():
    print("sharper symplectic induction")
    small=max((induction(n,k),n,k) for n in range(4,64) for k in range(2,n//2+1))
    assert small[0]<=C
    print("small maximum, ceiling in millionths",int(small[0]*10**6)+1,"at",small[1:])
    for k in (2,3):
        loss = (1-C)*(sum(split(j,2 if k==2 else j-1) for j in range(k+1,33))+TAIL)+TAIL
        slack = (2*C-1)*k-2*(1-C)
        assert loss<slack
        print("k, loss ceiling in millionths, slack",k,int(loss*10**6)+1,slack)
    for q,factor in [(2,2),(3,4)]:
        e=sum(min(1,factor*split(j,j-1,q)) for j in range(2,33))+factor*TAIL
        assert e < 4
        print("coupling q, ceiling in millionths",q,int(e*10**6)+1)
    assert 1-C-F(4,N)>TARGET
    error=4096*F(2,3)**48
    for q in (2,3,4,5,7,8,9):
        v=no_one("Sp",q,1,48)[48]-error
        print("Sp no part 1 tail q, floor in millionths",q,int(v*10**6))
        assert v > (F(238,1000) if q==2 else F(293,1000))
    assert F(11,30)-F(11,2*10**2)-F(11*12,4*(11**4-1)) > F(293,1000)
    assert F(293,1000)-F(4,N)>TARGET
    assert F(3,2)*(F(238,1000)-F(4,N-1))>TARGET
    assert F(1,3)-F(5,N)>TARGET
    p1,p2,p3=(F(2*3**i,3**(2*i)-1) for i in (1,2,3))
    cubic=1-p1+(p1**2-p2)/2-(p1**3-3*p1*p2+2*p3)/6
    print("no +/-1 cubic q=3",cubic)
    assert cubic==F(23767,58240)
    assert (cubic-F(5,N-1))*F(5,6)>TARGET
    assert (1-F(10,24)-F(5,N-1))/2>TARGET
    # Long negative tori, odd extensions and quadratic extensions.
    J=F(69,100)-F(2,N)
    assert J*(1-F(3,2*N))/2>TARGET
    assert F(2,3)*F(69,100)-F(1,6)-F(9,N)>TARGET
    lo=F(179,400)-F(4,N)
    hi=F(180,400)+F(3,N)
    c=1-(F(1,2)+sum(F(1,i) for i in range(1,6)))*F(6,N)-F(3,N)
    assert hi<c and lo*c-lo**2/2>TARGET
    intermediate()
    print("all orthogonal numerical bounds pass for n >= 20")


if __name__=="__main__":
    main()
