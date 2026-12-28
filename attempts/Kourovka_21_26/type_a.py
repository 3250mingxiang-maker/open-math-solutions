"""Exact estimates for PSL_n(q) and PSU_n(q) in Sections 80 and 81.

The arithmetic is integer or Fraction throughout. The 11 named small cases
use separate group calculations or known isomorphisms in Section 82.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import json

from sympy import factorint


def pt(x, p):
    assert x > 0 and p >= 2
    out = 1
    while x % p == 0:
        out *= p
        x //= p
    return out


@lru_cache(None)
def factors(x):
    assert x > 0
    d = {int(p): int(a) for p, a in factorint(x).items()}
    assert prod(p**a for p,a in d.items()) == x
    for p in d:
        assert d[p] > 0 and p > 1
        if p == 2:
            continue
        # Lucas criterion with a possibly different witness per divisor.
        for ell in factors(p-1):
            for a in range(2, p):
                assert pow(a,p-1,p) == 1
                if gcd(p, pow(a,(p-1)//ell,p)-1) == 1:
                    break
            else:
                raise RuntimeError("prime certificate failed")
    return tuple(sorted(d))


def sieve(bound):
    flags = [True]*bound
    for r in range(2,bound):
        if flags[r]:
            yield r
            for j in range(r*r,bound,r):
                flags[j] = False


def fields(bound):
    for r in sieve(bound):
        q, f = r, 1
        while q < bound:
            yield q,r,f
            q, f = q*r, f+1


def cutoff(n):
    return 9 if n == 3 else 8 if n == 4 else 5 if n <= 6 else 4


def generic(n):
    k = cutoff(n)
    q = 2**k
    h = n//2
    rho = F(q-1,q)**(n-1) * (1-F(3*n,(q-1)**(n-1-h)))
    coeff = (1+F(1,q))**n/(1-F(1,q-1))
    M = (2*(q+1))**(n-1)
    exponent = 6 if n == 3 else 4*(n-2)
    inner = 3*n*k*coeff*(F((2*n*(q+1))**2,q**(2*(n-1))) + F(n*M*M,q**exponent))
    field2 = 4*n*((4*(1+F(1,isqrt(q))))**2*q)**(n-1) * F(1,q**((n*n-1)//2))
    field3 = 2*n*M*M*(F(1,q**5)+F(k,q**6) if n == 3 else F(k,q**(2*(n*n-1)//3)))
    if n == 4:
        graph = 6*n*(F(M*M,q**9) + F((4*(q+1))**2,q**5))
    else:
        graph = 6*n*F(M*M,q**(n*n-1-h*(2*h+1)))
    colors = 24*n*F(k,q**(n-1))
    margin = rho-inner-field2-field3-graph-colors
    assert M <= q**(n*(n-1)//2) and margin > 0
    return [n,k,str(margin)]


def multiply(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return c


def polypow(a,n):
    c = [1]
    for _ in range(n):
        c = multiply(c,a)
    return c


def block_length(n,q,s,p):
    return next((i for i in range(1,n+1) if (q**i-s**i)%p == 0), None)


def ranks(n,q,s,p):
    """Polynomial for elements with p-th power one in the lifted Sylow."""
    if p == 2 and s*q%4 == 3:
        a = pt(q+s,2)
        base = [1,a,1]
        order = 4*a
        d = 2
        result = [1,1] if n%2 else [1]
    else:
        d = block_length(n,q,s,p)
        if d is None:
            return [1],1
        order = pt(q**d-s**d,p)
        base = [1]+[0]*(d-1)+[p-1]
        result = [1]
    b = n//d
    total = 2 if len(result) == 2 else 1
    while b:
        result = multiply(result,polypow(base,b%p))
        total *= order**(b%p)
        b //= p
        if not b:
            break
        base = polypow(base,p)
        base[d*(p-1)] += (p-1)*order**(p-1)
        order = p*order**p
        d *= p
    L = total//pt(q-s,p)
    assert L == pt(prod(q**i-s**i for i in range(2,n+1)),p)
    return result,L


def middle(n,q,s,r,f):
    """Use (101) and keep all large primes grouped by their block length."""
    assert 17 <= n < 40 and q+1 <= n and 2*f <= n
    N = n*(n-1)//2
    D = 1
    cost = F(0)
    def inner(coeff,L):
        small = sum(F(a*a,q**(j*(n-j))) for j,a in enumerate(coeff) if 1 <= j and 2*j < n)
        return small+F(L*L,q**((n*n+3)//4))
    for p in sieve(n+1):
        if p == r:
            continue
        coeff,L = ranks(n,q,s,p)
        if L > 1:
            cost += inner(coeff,L)/(p-1)
        D = max(D,pt(2*f,p)*L**2//pt(gcd(n,q-s),p))
        if p == 2:
            cost += F(L*L,q**(N-(n//2)**2))
        if f%p == 0:
            cost += F((2 if p == 2 else 1)*L*L,q**(N*(p-1)//p))
    for d in range(2,n+1):
        b = n//d
        c = (q**d-s**d)//(q-s)
        j = 0
        while (n+1)**(j+1) <= c:
            j += 1
        if not j:
            continue
        coeff = [comb(b,x//d)*(c-1)**(x//d) if x%d == 0 else 0 for x in range(b*d+1)]
        cost += F(j,n)*inner(coeff,c**b)
        D = max(D,c**(2*b))
    margin = 1-cost-F(6*D,q**N)
    assert margin > 0
    return [n,q,s,str(margin)]


@lru_cache(None)
def gl(n,q,s):
    return q**(n*(n-1)//2)*prod(q**i-s**i for i in range(1,n+1))


@lru_cache(None)
def cycles(n,p):
    """Counts indexed by number of p-cycles and allowing fixed points."""
    out = [1]
    tree = [1]
    w = 1
    m = n
    while m:
        out = multiply(out,polypow(tree,m%p))
        m //= p
        if not m:
            break
        child = polypow(tree,p)
        child.extend([0]*(w+1-len(child)))
        child[w] += (p-1)*p**(w-1)
        tree = child
        w *= p
    assert len(out) == n//p+1 and out[0] == 1
    return tuple(out)


def partitions(n,m,limit=None):
    if n == 0:
        yield ()
        return
    if m == 0:
        return
    for x in range(min(n,limit or n),0,-1):
        for t in partitions(n-x,m-1,x):
            yield (x,)+t


def assignments(part,m):
    ways = prod(range(m-len(part)+1,m+1))
    return ways//prod(factorial(i) for i in Counter(part).values())


def spectra(n,q,s,p):
    """Rows are (number of spectra, elements per spectrum, centralizer in D,
    r-part of that centralizer). Identify ordered spectra only up to scalars.
    """
    e = block_length(n,q,s,p)
    if e is None:
        return
    if e == 1:
        c = pt(q-s,p)
        special = p == 2 and s*q%4 == 3
        if special:
            a = pt(q+s,p)
        for part in partitions(n,p):
            if len(part) == 1:
                continue
            u = p if len(part) == p and part[-1] == part[0] else 1
            if special:
                z = ranks(n,q,s,p)[0][part[1]]
            else:
                z = 0
                for j,h in enumerate(cycles(n,p)):
                    if j > 0 and (len(part) < p or part[-1] < j):
                        continue
                    z += h*c**((p-1)*j)*(factorial(n-p*j)//prod(factorial(t-j) for t in part))
            m = assignments(part,p)
            assert z%u == 0 and (m*u)%p == 0
            yield (m*u//p,z//u,u*prod(gl(j,q,s) for j in part)//(q-s),
                   q**sum(j*(j-1)//2 for j in part))
        # Non-scalar p-th roots of a scalar that has no p-th root in the center.
        if n%p == 0:
            if special:
                z = sum(k*(4*a)**i*(a+2)**(n//2-2*i) for i,k in enumerate(cycles(n//2,2)))
            else:
                z = cycles(n,p)[n//p]*c**((p-1)*(n//p))
            assert z%p == 0
            yield (p-1,z//p,p*gl(n//p,q**p,s**p)//(q-s),q**(n*(n//p-1)//2))
    else:
        c = pt(q**e-s**e,p)
        b = n//e
        t = (p-1)//e
        for g in range(1,b+1):
            for part in partitions(g,t):
                m = assignments(part,t)
                z = 0
                for j,h in enumerate(cycles(b,p)):
                    if j > 0 and (len(part) < t or part[-1] < j*e or b-g < j):
                        continue
                    z += h*c**((p-1)*j)*(factorial(b-p*j)//(
                        factorial(b-g-j)*prod(factorial(i-j*e) for i in part)))*e**(g-(p-1)*j)
                a = n-g*e
                yield (m,z,gl(a,q,s)*prod(gl(i,q**e,s**e) for i in part)//(q-s),
                       q**(a*(a-1)//2+e*sum(i*(i-1)//2 for i in part)))

def graph(n,q,s):
    h = n//2
    if s*q%4 == 1:
        c = pt(q-s,2)
        ms = sum(w*c**(n-j-1) for j,w in enumerate(cycles(n,2)))
        ma = 0 if n%2 else cycles(n,2)[h]*c**(h-1)
    else:
        a = pt(q+s,2)
        ms = pt(gl(n,q,s)//(q-s),2)
        ma = 0 if n%2 else sum(w*(4*a)**j*2**(h-2*j) for j,w in enumerate(cycles(h,2)))//2
    skew = q**(h*h)*prod(q**(2*i)-1 for i in range(1,h+1))
    sym = skew if n%2 else 2*q**(h*(h-1))*(q**h+1)*prod(q**(2*i)-1 for i in range(1,h))
    return ms,ma,sym,skew


def free_torus(n,q,s,r,f,d):
    h = n//2
    torus = ((q-1)**(n-1) if s == 1 else (q*q-1)**h//(1 if n%2 else q+1))//d
    b = pt(2*f,r)
    bad = 0
    if r == 2:
        bad = (q-1)**h
        if s == 1 and f%2 == 0:
            bad += (q-1)**h + (isqrt(q)-1)**(n-1)
    elif b != 1:
        q0 = r**(f//r)
        bad = (q0-1)**(n-1) if s == 1 else (q0*q0-1)**h
    free = ((max(0,torus-bad)+b-1)//b)*b
    if r != 2:
        assert free >= 2*b
    assert free <= torus
    return free


# Signed dimension: negative for unitary groups.
local = {(3,2),(4,2),(3,4),(-3,3),(-4,2),(-6,2),
         (3,3),(4,3),(-4,3),(-5,2),(-3,8)}


def small(n,q,s,r,f):
    h = n//2
    N = n*(n-1)//2
    u = q**N
    d = gcd(n,q-s)
    B = gl(n,q,s)//(q-s)
    S = B//d
    reg = free_torus(n,q,s,r,f,d)*u*u
    Dr = pt(2*f,r)*u*u
    other = set(factors(2*f))
    for i in range(2,n+1):
        other.update(factors(q**i-s**i))
    other.discard(r)
    win = max(pt(B*2*f,p)*pt(S,p) for p in other)
    max_order = max(pt(B*2*f,p) for p in other)
    full = F(0)
    side = F(0)
    for p in sorted(other):
        total = 0
        for m,z,c,a in spectra(n,q,s,p):
            assert B%c == 0 and pt(c,r) == a
            total += z*m
            full += F(z*z*m*c,(p-1)*B)
            side += F(z*z*m*a,(p-1)*u)
        assert total < pt(B,p)
        if p == 2:
            ms,ma,sym,skew = graph(n,q,s)
            full += F(ms*ms*sym+ma*ma*skew,S)
            side += F(ms*ms*q**((n-1)**2//4)+ma*ma*q**(h*h),u)
        if f%p == 0:
            v = r**(f//p)
            for a in ([1,-1] if p == 2 and s == 1 else [s]):
                m = pt(B,p)
                if p == 2 and s == 1:
                    c = pt(q-1,2)
                    z = pt(v+a,2)
                    m = sum(w*c**j*z**(n-2*j-1) for j,w in enumerate(cycles(n,p)) if 2*j < n)
                    if n%2 == 0:
                        m += cycles(n,2)[h]*c**(h-1)*pt(v-a,2)
                full += F(m*m*(gl(n,v,a)//(v-a)),S)
                side += F(m*m*v**N,u)
    margin = {"side": 1-side-(F(6*max_order,u) if r == 2 else F(6*win,Dr)),
              "all": F(reg-6*max(win,Dr),S)-full}
    start = reg-(2 if r == 2 else 1)*Dr
    if start > 0:
        margin["first"] = F(start,S)*(1-F(6*win,Dr))-full
    method = max(margin,key=margin.get)
    best = margin[method]
    if (n*s,q) in local:
        assert best <= 0
        method = "local"
    else:
        assert best > 0, (n,q,s)
    return [n,q,s,reg//Dr,Dr,win,max_order,str(full),str(side),method,str(best)]


def main():
    data = dict(tail=[],middle=[],small=[])
    for n in range(3,40):
        data["tail"].append(generic(n))
        for q,r,f in sorted(fields(2**cutoff(n))):
            for s in (1,-1):
                if (n,q,s) == (3,2,-1):
                    continue
                if n >= 17:
                    data["middle"].append(middle(n,q,s,r,f))
                else:
                    data["small"].append(small(n,q,s,r,f))
    assert { (x[0]*x[2],x[1]) for x in data["small"] if x[-2] == "local" } == local
    for name,table in data.items():
        live = [x for x in table if x[-2] != "local"]
        low = min(live,key=lambda x:F(x[-1]))
        print(name,len(table),"least positive margin at",low[:2 if name == "tail" else 3],
              "floor in millionths",int(F(low[-1])*10**6))
    print("Small methods",sorted(Counter(x[-2] for x in data["small"]).items()))
    text = json.dumps(data,separators=(",",":")).replace("],[","],\n[")
    Path("type_a.json").write_text(text+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
