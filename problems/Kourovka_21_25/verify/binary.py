"""Exact GF(2) polynomials and symplectic matrices. Bit i is coefficient i.
Matrices are tuples of image columns. Coordinates occur in hyperbolic pairs.
"""
from functools import lru_cache
from math import gcd
from random import Random


def mod(a,b):
    n = b.bit_length()
    while (d := a.bit_length()-n) >= 0:
        a ^= b << d
    return a


def quo(a,b):
    n, q = b.bit_length(),0
    while (d := a.bit_length()-n) >= 0:
        a ^= b << d
        q ^= 1 << d
    assert not a
    return q


def pgcd(a,b):
    while b:
        a,b = b,mod(a,b)
    return a


def mul(a,b):
    v = 0
    while b:
        low = b & -b
        v ^= a << (low.bit_length()-1)
        b ^= low
    return v


SQ = [mul(a,a) for a in range(256)]


def square(a,f):
    b,j = 0,0
    while a:
        b ^= SQ[a & 255] << j
        j += 16
        a >>= 8
    return mod(b,f)


def powmod(a,k,f):
    v = 1
    while k:
        if k & 1:
            v = mod(mul(v,a), f)
        k >>= 1
        if k:
            a = square(a,f)
    return v


def irreducible(f):
    n = f.bit_length()-1
    if n == 1:
        return True
    a = 2
    for i in range(1,n//2+1):
        a = square(a,f)
        if pgcd(a^2,f) != 1:
            return False
    return True


@lru_cache(None)
def field(n):
    rng = Random(n)
    while True:
        f = 1 | 1<<n | rng.getrandbits(n)
        if irreducible(f):
            return f


def mv(A,x):
    v = 0
    while x:
        bit = x & -x
        v ^= A[bit.bit_length()-1]
        x ^= bit
    return v


def mm(A,B):
    return tuple(mv(A,b) for b in B)


def ident(n):
    return tuple(1<<i for i in range(n))


def mpow(A,k):
    B = ident(len(A))
    while k:
        if k&1:
            B = mm(A,B)
        k >>= 1
        if k:
            A = mm(A,A)
    return B


def transpose(A):
    B = [0]*len(A)
    for i,x in enumerate(A):
        while x:
            b = x & -x
            B[b.bit_length()-1] |= 1<<i
            x ^= b
    return tuple(B)


EVEN = sum(1<<i for i in range(0,256,2))


def flip(x):
    return ((x & EVEN)<<1) | ((x>>1)&EVEN)


def quad(x):
    return (x & (x>>1) & EVEN).bit_count() & 1


def inverse_sp(A):
    T = transpose(A)
    return tuple(flip(T[i^1]) for i in range(len(A)))


def symplectic(A):
    return mm(inverse_sp(A),A) == ident(len(A))


def random_sp(n,seed):
    rng = Random(seed)
    cols, dual = [], []
    for _ in range(n//2):
        def project():
            v = rng.getrandbits(n)
            for i in range(0,len(cols),2):
                if (v & dual[i]).bit_count() & 1:
                    v ^= cols[i+1]
                if (v & dual[i+1]).bit_count() & 1:
                    v ^= cols[i]
            return v
        a = project()
        while not a:
            a = project()
        b = project()
        fa = flip(a)
        while (fa & b).bit_count() % 2 == 0:
            b = project()
        cols.extend([a,b])
        dual.extend([fa,flip(b)])
    return tuple(cols)


@lru_cache(None)
def block(k,r):
    # Build an element with minimal symplectic rank k, then verify its order
    # and the standard alternating form directly.
    assert pow(4,k,r) == 1 and all(pow(4,i,r)!=1 for i in range(1,k))
    split = pow(2,k,r) == 1
    n = k if split else 2*k
    f = field(n)
    e, rem = divmod((1<<n)-1,r)
    assert rem == 0
    a = 1
    for v in range(2,1<<n):
        a = powmod(v,e,f)
        if a != 1:
            break
    assert a != 1 and powmod(a,r,f) == 1
    M = tuple(mod(a<<i,f) for i in range(n))
    if split:
        ai = powmod(a,r-1,f)
        D = transpose(tuple(mod(ai<<i,f) for i in range(n)))
        def interleave(x):
            return sum(((x>>j)&1) << (2*j) for j in range(k))
        A = tuple(c for i in range(k) for c in
                  [interleave(M[i]), interleave(D[i])<<1])
    else:
        # Pairing is the absolute trace of u * conjugate(v).
        def trace(x):
            z = 0
            for _ in range(n):
                z ^= x
                x = square(x,f)
            assert z in (0,1)
            return z
        traces = [trace(mod(1<<i,f)) for i in range(2*n-1)]
        B = tuple(sum(traces[i+j]<<i for i in range(n)) for j in range(n))
        F = tuple(mv(B,powmod(1<<i,1<<k,f)) for i in range(n))
        assert F == transpose(F) and not any(c & (1<<i) for i,c in enumerate(F))
        # Symplectic Gram-Schmidt on the elements (vector, paired functional).
        left, C, D = list(zip(ident(n),F)), [], []
        while left:
            x,fx = left.pop()
            y,fy = left.pop(next(i for i,(w,_) in enumerate(left)
                                 if (w&fx).bit_count() & 1))
            C.extend([x,y])
            D.extend([fy,fx])
            for i,(v,h) in enumerate(left):
                if (v & fx).bit_count() & 1:
                    v,h = v^y,h^fy
                if (v & fy).bit_count() & 1:
                    v,h = v^x,h^fx
                left[i] = v,h
        A = mm(transpose(D),mm(M,C))
    assert A != ident(2*k) and mpow(A,r) == ident(2*k) and symplectic(A)
    return A


def eliminate(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()-1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return pivots


def common_quadratic(A,B):
    # Q0(x) + dot(ell,x) is invariant iff it is invariant on basis vectors,
    # since the difference is a linear form. RHS lives in bit zero.
    rows = (((x^(1<<i))<<1) | quad(x) for M in (A,B) for i,x in enumerate(M))
    return 0 not in eliminate(rows)


def charpoly(A):
    # Successive cyclic subquotients. Previously completed chains span an
    # invariant subspace, and have polynomial tag zero in the next chain.
    n = len(A)
    pivots = [None]*n
    result = 1
    for i in range(n):
        if pivots[i] is not None:
            continue
        v, j, new = 1<<i,0,[]
        while True:
            x, tag = v, 1<<j
            while x and pivots[t := x.bit_length()-1] is not None:
                base, rel = pivots[t]
                x, tag = x^base, tag^rel
            if not x:
                result = mul(result,tag)
                for u in new:
                    pivots[u] = (pivots[u][0],0)
                break
            pivots[t] = (x,tag)
            new.append(t)
            v = mv(A,v)
            j += 1
    assert result.bit_length() == n+1 and result & 1
    return result


def profile(poly):
    # Return gcd of primary dimensions and any irreducible factor of
    # degree above half the total. Repeated factors contribute multiplicity.
    n, d, c, a = poly.bit_length()-1, 0, 0, 2
    while poly != 1:
        e = poly.bit_length()-1
        if 2*(d+1) > e:
            c = gcd(c,e)
            return c, poly if 2*e>n else None
        d += 1
        a = square(a,poly)
        g = pgcd(a^2,poly)
        if g == 1:
            continue
        mult = 0
        while g != 1:
            h = quo(poly,g)
            mult += 1
            nxt = pgcd(g,h)
            if nxt != g:
                c = gcd(c,d*mult)
            poly,g = h,nxt
        a = mod(a,poly)
    return c,None


@lru_cache(None)
def nonprimitive_part(e):
    b = (1<<e)-1
    for i in range(1,e):
        if e%i==0:
            while (v := gcd(b,(1<<i)-1)) > 1:
                b //= v
    return ((1<<e)-1)//b


def large_factor(poly):
    e = poly.bit_length()-1
    # Index e primitive primes are 1 mod e. After the nonprimitive part is
    # killed, an order at most 2e+1 must divide either e+1 or 2e+1.
    v = powmod(2,nonprimitive_part(e),poly)
    return powmod(v,e+1,poly) != 1 and powmod(v,2*e+1,poly) != 1


def irreducible_action(A,B,Z,poly,long):
    # Evaluate the complementary factor at Z to obtain a vector in the
    # unique large irreducible primary constituent.
    f = quo(poly,long)
    for v in ident(len(A)):
        x = 0
        for i in range(f.bit_length()-1,-1,-1):
            x = mv(Z,x)
            if f>>i & 1:
                x ^= v
        if x:
            break
    assert x
    pivots, queue = {}, []
    def add(v):
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                queue.append(v)
                break
            v ^= pivots[i]
    add(x)
    for x in queue:
        add(mv(A,x))
        add(mv(B,x))
        if len(pivots)==len(A):
            return True
    return False
