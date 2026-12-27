"""Exact projective permutation models. Coordinates are row vectors.

L, U, S denote PSL, PSU, PSp. B, D+, D- denote the simple orthogonal
groups. Sz is the Suzuki group. The constructions only require containment
of the generators in the stated group. A successful orbit certificate
proves equality of orders independently of how they were sampled.
"""
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from random import Random

import numpy as np
from sympy import factorint


@lru_cache(None)
def factors(n):
    return {int(p): int(k) for p, k in sorted(factorint(n).items())}


def field_size(q):
    ((p, e),) = factors(q).items()
    assert p**e == q
    return p, e


class Field:
    """Base-p digits, low coefficient first. Use the first monic modulus
    for which every nonzero residue is invertible. The zero-divisor check
    is exhaustive. Prime fields have the usual modular arithmetic.
    """
    def __init__(self, q):
        p, e = field_size(q)
        self.q, self.p = q, p
        a = np.arange(q, dtype=np.int64)
        if e == 1:
            self.A = (a[:, None] + a) % q
            self.M = (a[:, None] * a) % q
        else:
            digits = np.array([(a // p**i) % p for i in range(e)])
            self.A = sum((d[:, None] + d) % p * p**i for i, d in enumerate(digits))
            terms = np.zeros((2*e-1, q, q), dtype=np.int64)
            for i in range(e):
                for j in range(e):
                    terms[i+j] += digits[i, :, None] * digits[j]
            for m in range(1, q):
                if m % p == 0:
                    continue
                t = terms.copy()
                for i in range(2*e-2, e-1, -1):
                    t[i-e:i] -= digits[:, m, None, None] * (t[i] % p)
                mul = sum((t[i] % p)*p**i for i in range(e))
                if mul[1:, 1:].all():
                    self.M = mul
                    break
        self.neg = np.argmax(self.A == 0, axis=1)
        self.inv = np.argmax(self.M == 1, axis=1)
        assert (self.M[a[1:], self.inv[1:]] == 1).all()

    def powers(self, k):
        t = np.ones(self.q, dtype=np.int64)
        for _ in range(k):
            t = self.M[t, np.arange(self.q)]
        return t

    def total(self, terms):
        y = 0
        for x in terms:
            y = self.A[y, x]
        return y


def group_order(f, n, q):
    m = n//2
    if f in ('L', 'U'):
        sign = 1 if f == 'L' else -1
        return (q**(n*(n-1)//2) * prod(q**i - sign**i for i in range(2, n+1))
                // gcd(n, q-sign))
    if f in ('S', 'B'):
        return q**(m*m) * prod(q**(2*i)-1 for i in range(1, m+1)) // gcd(2, q-1)
    if f in ('D+', 'D-'):
        r = q**m - (1 if f == 'D+' else -1)
        return q**(m*(m-1)) * r * prod(q**(2*i)-1 for i in range(1, m)) // gcd(4, r)
    assert f == 'Sz' and n == 4
    return q**2 * (q**2+1) * (q-1)


def projective_points(n, q):
    pieces = []
    for i in range(n):
        t = np.zeros((q**i, n), dtype=np.int64)
        t[:, n-1-i] = 1
        for j in range(i):
            t[:, n-1-j] = (np.arange(q**i) // q**j) % q
        pieces.append(t)
    return np.concatenate(pieces)


def model(f, n, q):
    """Return the expected order and a deterministic list of permutations."""
    rng = Random(f'{f}/{n}/{q}/models')
    Q = q*q if f == 'U' else q
    F = Field(Q)
    A, M, neg, inv = F.A, F.M, F.neg, F.inv
    order = group_order(f, n, q)
    if f == 'Sz':
        assert F.p == 2 and q >= 8 and isqrt(2*q)**2 == 2*q
        th = F.powers(isqrt(2*q))
        def c(a, b):
            return F.total([M[M[a, a], th[a]], M[a, b], th[b]])
        # Downs--Jones, section 2.1. Use their lower triangular matrices.
        X = np.array([[1, 0, 0, 0]] +
                     [[c(a, b), b, a, 1] for a, b in product(range(q), repeat=2)])
        X = M[X, inv[X[np.arange(len(X)), np.argmax(X != 0, axis=1)]][:, None]]
    else:
        X = projective_points(n, Q)
    if f == 'U':
        sigma = F.powers(q)
        trace_zero = [a for a in range(1, Q) if A[a, sigma[a]] == 0]
        X = X[F.total(M[x, sigma[x]] for x in X.T) == 0]
    if f in ('B', 'D+', 'D-'):
        if f == 'D-':
            # x^2 + xy + d y^2 is anisotropic.
            d = next(k for k in range(1, q) if all(
                F.total([M[t,t], t, k]) != 0 for t in range(q)))
        def quad(Y):
            val = F.total(M[Y[..., j], Y[..., j+1]] for j in range(0, n-1, 2))
            x, y = Y[..., -2], Y[..., -1]
            if f == 'B':
                return A[val, M[y, y]]
            if f == 'D-':
                return F.total([val, M[x, x], M[d, M[y, y]]])
            return val
        X = X[quad(X) == 0]
    base = np.array([Q**i for i in range(n)], dtype=np.int64)
    assert Q**n < 2**62
    labels = X @ base
    sort = np.argsort(labels)
    keys = labels[sort]
    ident = np.arange(len(X), dtype=np.intp)
    def perm(Y):
        leading = np.argmax(Y != 0, axis=1)
        scalars = inv[Y[ident, leading]]
        y = M[Y, scalars[:, None]]
        v = sort[np.searchsorted(keys, y @ base)]
        assert np.array_equal(X[v], y) and np.array_equal(np.sort(v), ident)
        return v.astype(np.intp)
    def scalar():
        return rng.randrange(1, Q)
    def vec():
        return np.array([rng.randrange(Q) for _ in range(n)])
    def reflect():
        w = vec()
        while not (a := quad(w)):
            w = vec()
        # Q(X) = 0 on the point set. Use -B(X,w)/Q(w).
        b = A[quad(A[X, w]), neg[a]]
        return perm(A[X, M[M[b, neg[inv[a]]][:, None], w]])
    gens = []
    if f == 'Sz':
        gens.append(perm(X[:, ::-1]))
        for _ in range(12):
            a, b = rng.randrange(q), rng.randrange(q)
            U = np.array([[1, 0, 0, 0], [a, 1, 0, 0],
                          [A[M[th[a], a], b], th[a], 1, 0], [c(a,b), b, a, 1]])
            gens.append(perm(F.total(M[X[:, i, None], U[i]] for i in range(4))))
    elif f == 'L':
        for i in range(n):
            for a in sorted({1, F.p if Q > F.p else 1}):
                Y = X.copy()
                j = (i+1) % n
                Y[:, j] = A[X[:, j], M[a, X[:, i]]]
                gens.append(perm(Y))
    else:
        for _ in range(4*n+12):
            if f == 'S':
                assert n % 2 == 0
                w, a = vec(), scalar()
                form = np.concatenate((w[n//2:], neg[w[:n//2]]))
            elif f == 'U':
                w, a = X[rng.randrange(len(X))], rng.choice(trace_zero)
                form = sigma[w]
            else:
                # The commutator of two reflections is in Omega.
                h = reflect()[reflect()]
                gens.append(h[h])
                continue
            b = M[a, F.total(M[X[:, i], form[i]] for i in range(n))]
            gens.append(perm(A[X, M[b[:, None], w]]))
    return order, gens
