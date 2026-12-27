"""Finite rational certificates for the classical subspace bounds in solution.md.

The torus model tests *necessary* conditions for invariant subspaces in the
isometry groups. Failure probabilities are lower bounds on derangements.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import gcd
from functools import cache
from explore import divisors, mobius, ramanujan, masses

TARGET = F(89,325)
C = 1-TARGET


@cache
def split(j,k,q):
    return sum((F(q**d+1, q**j-1) for d in divisors(j) if d <= k), F(0))


def inductive(n,k,q,det=True):
    # q=2 and q=3 stand for all fields >= their value by monotonicity.
    z = F(k)
    for j in range(k+1,n+1):
        e = split(j,k,q)
        if j == n and det:
            e *= q+1
        if j > n-k:
            z += min(e,1)
        elif j >= n-k-1:
            z += 1
        else:
            z += C + (1-C)*e
    return z/n


def exp_series(b):
    w = [F(1)]
    for m in range(1,len(b)):
        w.append(sum(b[j]*w[m-j] for j in range(1,m+1))/m)
    return w


def unit_factor(q,e,d,m):
    def order(i):
        return q**i-(-1)**i
    return exp_series([F(0)] + [
        F(sum(mobius(t)*order(d//t) for t in divisors(d) if r*t % e == 0), d*order(d*r))
        for r in range(1,m+1)])


def sp_div(q,j,d):
    # Probability that the q-orbit of the unordered reciprocal pair has
    # length dividing d, averaged over the sign of a cycle of length j.
    s = gcd(2,q-1)
    if (j//d)%2:
        return (F(q**d-1,q**j-1)+F(q**d+1,q**j+1))/2
    return (F(2*q**d-s,q**j-1)+F(s,q**j+1))/2


def sp_factor(q,d,m):
    return exp_series([F(0)] + [
        sum(mobius(t)*sp_div(q,d*r,d//t) for t in divisors(d))/d
        for r in range(1,m+1)])


def interior():
    # For j>=33, split(j,k,2) <= 4*2^(-floor(j/2)).
    tail = F(16,2**16)
    for k in (2,3):
        # k=3 here allows all proper divisors in the error estimate, so
        # this second line covers every k>=3.
        s = sum(split(j,2 if k==2 else j-1,2) for j in range(k+1,33)) + tail
        loss = (1-C)*s + 3*tail
        slack = (2*C-1)*k - 2*(1-C)
        assert loss < slack
        print("infinite tail k", k, "loss <", int(loss*10**6)+1, "millionths, slack >", int(slack*10**6))
    bad = {}
    for q,det in [(2,True),(3,True),(2,False)]:
        cases = [(n,k) for n in range(4,64) for k in range(2,n//2+1)
                 if inductive(n,k,q,det)>C]
        bad[q,det] = cases
        print("finite exceptions", q, det, cases)
    assert not bad[3,True]
    dp = {e:masses(10,lambda d,m:unit_factor(2,e,d,m)) for e in (1,3)}
    sp = masses(10,lambda d,m:sp_factor(2,d,m))
    for n in range(1,11):
        assert sum(dp[1][n].values()) == sum(sp[n].values()) == 1
        assert sum(dp[3][n].values()) == 0
    for n,k in bad[2,True]:
        for a in divisors(gcd(3,n)):
            v = sum(ramanujan(e,a)*sum(x for mask,x in dp[e][n].items()
                                       if not (mask>>k)&1) for e in dp)
            print("unitary q=2",n,k,a,v)
            assert v >= TARGET
    for n,k in bad[2,False]:
        v = sum(x for mask,x in sp[n].items() if not (mask>>k)&1)
        print("symplectic q=2",n,k,v)
        assert v >= TARGET


def no_one(kind,q,e,N):
    # D_0^e = 1. Untwisted series include the unrestricted factor 1/(1-u).
    def beta(j):
        if kind == "Sp":
            return sp_div(q,j,1)
        return F(q+1,q**j-(-1)**j) if j%e==0 else F(0)
    return exp_series([F(0)]+[int(e==1)-beta(j) for j in range(1,N+1)])


def ends():
    N = 48
    err = 4096*F(2,3)**N
    # A uniform comparison for n>=N with the untwisted degree-N value.
    assert 10*err < F(1,5000)
    for q in (2,3,4,5,7,8,9):
        D = {e:no_one("U",q,e,N+4) for e in divisors(q+1)}
        S = no_one("Sp",q,1,N+4)
        def u(n,a,block=False):
            # Use at most one single Jordan block on a norm-one eigenvalue.
            v = sum(ramanujan(e,a)*D[e][n] for e in D)
            if block:
                for m in range(2,n+1):
                    v += F(1,q**(m-1))*sum(ramanujan(e,a)*D[e][n-m] for e in D if m%e==0)
            return v
        mu = min((u(n,a,True),n,a) for n in range(2,N+4) if n>2 or q>=4
                 for a in divisors(gcd(n,q+1)) if (q,n)!=(2,3))
        ms = min((S[n]+(S[n-2]/4 + (F(1,8) if n==3 else 0) if q==2 else 0),n)
                 for n in range(2,N+4) if (q,n)!=(2,2))
        assert mu[0] >= TARGET and ms[0] >= TARGET, (q,mu,ms)
        # In the infinite range use just m=2,3 for U and rank 2 for Sp(2n,2).
        tu = (D[1][N] - (q+1)*err)*(1+F(1,q)+F(1,q*q))
        ts = (S[N]-err)*(F(5,4) if q==2 else F(1))
        assert min(tu,ts) >= TARGET
        print("ends q",q,"U min",mu,"Sp min",ms,"tail lower millionths",int(tu*10**6),int(ts*10**6))


if __name__ == "__main__":
    interior()
    ends()
