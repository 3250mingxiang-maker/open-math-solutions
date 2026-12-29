"""Finite tests for the trace fields in linear_semisimple.md."""
from itertools import islice, product
from collections import Counter
from check_rank_two import Field, eye, det2, companion, quadratic_menu

count = Counter()


def irr(f, d):
    # Ascending coefficients. For d <= 5 a reducible polynomial has a
    # monic factor of degree one or two.
    assert 2 <= d <= 5
    def divides(p, g):
        a = p[:]
        while len(a) >= len(g):
            v = a[-1]
            for i, y in enumerate(reversed(g), 1):
                a[-i] = f.A[a[-i]][f.N[f.M[v][y]]]
            assert not a.pop()
        return not any(a)
    gs = [list(c)+[1] for j in range(1, d//2+1)
          for c in product(f.F, repeat=j) if c[0]]
    for a in product(f.F, repeat=d):
        if a[0]:
            p = list(a)+[1]
            if not any(divides(p, g) for g in gs):
                yield p


def quad(x, y, z, w):
    return [a+b for a, b in zip(x, y)]+[a+b for a, b in zip(z, w)]


def windows(f, p, l):
    d, two = len(p)-1, f.A[1][1]
    n = 3*(d+l)
    I = eye(d)
    O = [[0]*d for _ in range(d)]
    T = [[int(i == j+1) for j in range(d)] for i in range(d)]
    for j in range(d):
        T[j][-1] = f.N[p[j]]
    B = f.sub(f.scale(two, I), T)
    # Three-cycles on the input. All summands have the same polynomial.
    X, H = [[0]*n for _ in range(n)], eye(n)
    for u in range(d+l):
        a = 3*u
        X[a+1][a] = X[a+2][a+1] = X[a][a+2] = 1
        if u < d:
            H[a+1][a] = 1
            for j in range(d):
                H[a+1][3*j+2] = B[u][j]
        else:
            H[a+1][a+1] = f.N[1]
    D = f.mm(f.inv(X), f.mm(f.inv(H), f.mm(X, H)))
    assert f.rank(f.sub(D, eye(n))) == 2*(d+l)
    idx = [3*i for i in range(d)]+[3*i+1 for i in range(d)]
    R = [[D[i][j] for j in idx] for i in idx]
    assert all(not D[i][j] for j in idx for i in range(n) if i not in idx)
    for j in range(3*d, n):
        if j % 3 != 2:
            assert [row[j] for row in D] == [f.N[1] if i == j else 0 for i in range(n)]
    C = quad(O, f.scale(f.N[1], I), I, T)
    P = quad(I, f.sub(I, B), O, I)
    assert f.rank(P) == 2*d and f.mm(R, P) == f.mm(P, C) and f.cyclic(C)
    count["negative_mixed" if l else "trace_only"] += 1


def change_basis(f, M):
    for a, b in ((1, 0), (0, 1), (1, 1)):
        v = f.mm(M, [[a], [b]])
        P = [[a, v[0][0]], [b, v[1][0]]]
        if det2(f, P):
            return P
    raise AssertionError("matrix is scalar")


def low(p, d):
    # Exhaust trace-field extensions represented in check_rank_two.Field.
    f, e = Field(p), Field(p**d)
    menu = quadratic_menu(e)
    def expand(X):
        Z = [[0]*(2*d) for _ in range(2*d)]
        for i, j, h, k in product(range(2), range(2), range(d), range(d)):
            Z[d*i+h][d*j+k] = (e.M[X[i][j]][p**k]//p**h) % p
        return Z
    for tau in range(p, p**d):
        U = expand(companion(e, tau, 1))
        assert f.cyclic(U) and f.rank(f.sub(U, eye(2*d))) == 2*d
        inputs = list(product(f.F, f.nz))
        inputs.extend((e.M[tau][a], e.M[a][a]) for a in f.nz)
        for t, delta in inputs:
            T = companion(e, t, delta)
            a, b, c, z = menu[t, delta][1, tau][t]
            V = [[a, b], [c, z]]
            Y = e.mm(T, V)
            P, Q = expand(change_basis(e, Y)), expand(change_basis(e, V))
            X, D, S = map(expand, (T, V, Y))
            assert f.mm(X, D) == S
            assert f.rank(P) == f.rank(Q) == 2*d
            assert f.mm(S, P) == f.mm(P, X)
            assert f.mm(D, Q) == f.mm(Q, U)
            count["scaled_input" if t >= p else "repeated_input"] += 1


if __name__ == "__main__":
    assert __debug__
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        f = Field(q)
        for d in (2, 3, 4, 5):
            for g in islice(irr(f, d), 4):
                windows(f, g, 0)
                if f.N[1] != 1:
                    windows(f, g, 2)
        print("verified windows over", q)
    for p, d in ((2, 2), (2, 3), (3, 2)):
        low(p, d)
        print("verified restriction", p**d, "to", p)
    print(dict(count))
    print("all trace-field checks passed")
