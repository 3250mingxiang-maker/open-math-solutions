"""Exact local tests for linear_rank_two.md, using plain Python finite fields."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from random import Random

tally = Counter()
rng = Random(31219)


class Field:
    def __init__(self, q):
        self.q = q
        self.F = tuple(range(q))
        self.nz = self.F[1:]

        def add(x, y):
            if q in (4, 8):
                return x ^ y
            if q == 9:
                return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
            return (x+y) % q

        def mul(x, y):
            if q in (4, 8):
                z = 0
                while y:
                    if y & 1:
                        z ^= x
                    x <<= 1
                    if x >= q:
                        x ^= 7 if q == 4 else 11
                    y >>= 1
                return z
            if q == 9:
                a, b, c, d = x%3, x//3, y%3, y//3
                return (a*c-b*d)%3+3*((a*d+b*c)%3)
            return (x*y) % q

        F = self.F
        self.A = [[add(x, y) for y in F] for x in F]
        self.M = [[mul(x, y) for y in F] for x in F]
        self.N = [self.A[x].index(0) for x in F]
        self.I = [None] + [self.M[x].index(1) for x in self.nz]
        for x, y, z in product(F, repeat=3):
            assert mul(x, mul(y, z)) == mul(mul(x, y), z)
            assert mul(x, add(y, z)) == add(mul(x, y), mul(x, z))
        for g in self.nz:
            self.logs, self.powers = {}, []
            v = 1
            while v not in self.logs:
                self.logs[v] = len(self.powers)
                self.powers.append(v)
                v = mul(v, g)
            if len(self.logs) == q-1:
                break
        assert len(self.logs) == q-1

    def power(self, x, i):
        return self.powers[(self.logs[x]*i) % (self.q-1)]

    def mm(self, X, Y):
        A, M = self.A, self.M
        R = []
        for row in X:
            r = [0]*len(Y[0])
            for v, z in zip(row, Y):
                if v:
                    mv = M[v]
                    for i, w in enumerate(z):
                        r[i] = A[r[i]][mv[w]]
            R.append(r)
        return R

    def sub(self, X, Y):
        return [[self.A[v][self.N[w]] for v, w in zip(x, y)] for x, y in zip(X, Y)]

    def scale(self, x, T):
        return [[self.M[x][y] for y in row] for row in T]

    def reduce(self, X):
        A, M, N, I = self.A, self.M, self.N, self.I
        X = [list(x) for x in X]
        i, cols = 0, []
        for j in range(len(X[0])):
            h = next((k for k in range(i, len(X)) if X[k][j]), None)
            if h is None:
                continue
            X[h], X[i] = X[i], X[h]
            row = M[I[X[i][j]]]
            X[i] = [row[v] for v in X[i]]
            for k in range(len(X)):
                if k != i and X[k][j]:
                    row = M[N[X[k][j]]]
                    X[k] = [A[v][row[w]] for v, w in zip(X[k], X[i])]
            cols.append(j)
            i += 1
            if i == len(X):
                break
        return cols, X

    def inv(self, X):
        cols, Y = self.reduce([u+v for u, v in zip(X, eye(len(X)))])
        assert cols == list(range(len(X)))
        return [u[len(X):] for u in Y]

    def rank(self, X):
        return len(self.reduce(X)[0])

    def ranks(self, X):
        U, R = self.sub(X, eye(len(X))), []
        V = U
        for _ in X:
            R.append(self.rank(V))
            if R[-1] == 0:
                return R
            V = self.mm(V, U)
        return R

    def check_type(self, D, beta, tau, scalar=False):
        # Compute the restriction to im(D-I) from independent columns.
        Z = self.sub(D, eye(len(D)))
        cols, _ = self.reduce(Z)
        assert len(cols) == 2
        B = [[row[j] for j in cols] for row in Z]
        DB = self.mm(D, B)
        s, T = self.reduce([u+v for u, v in zip(B, DB)])
        assert s == [0, 1]
        U = [T[0][2:], T[1][2:]]
        assert self.mm(B, U) == DB
        assert det2(self, U) == beta and self.A[U[0][0]][U[1][1]] == tau
        assert isscalar(U) == scalar, (D, U, scalar)

    def cyclic(self, X):
        P = eye(len(X))
        rows = []
        for _ in X:
            rows.append(sum(P, []))
            P = self.mm(P, X)
        return self.rank(rows) == len(X)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det2(F, U):
    a, b = U[0]
    c, d = U[1]
    return F.A[F.M[a][d]][F.N[F.M[b][c]]]


def isscalar(U):
    return U[0][0] == U[1][1] and U[0][1] == U[1][0] == 0


def jordan(n, *pairs):
    X = eye(n)
    for entry in pairs:
        i, j = entry[:2]
        X[i-1][j-1] = entry[2] if len(entry) == 3 else 1
    return X


def block(T, S, B):
    return [T[0]+B[0], T[1]+B[1], [0, 0]+S[0], [0, 0]+S[1]]


def promotion(F):
    # w=e_1, xw=e_2, x^2w=e_3. A general fourth companion column.
    A, M, N = F.A, F.M, F.N
    for beta in F.nz:
        specs = [(tau, False, 1) for tau in F.F]
        specs.extend((A[z][z], True, z) for z in F.nz if M[z][z] == beta)
        for tau, scalar, r in specs:
            for _ in range(8):
                x = [[0, 0, 0, rng.choice(F.nz)],
                     [1, 0, 0, rng.choice(F.F)],
                     [0, 1, 0, rng.choice(F.F)],
                     [0, 0, 1, rng.choice(F.F)]]
                T = eye(4)
                if beta != 1:
                    T[0] = [beta]+[rng.choice(F.F) for _ in range(3)]
                phi_u = T[0][1]
                if scalar and r == 1:
                    f = [0, 0, 0, 1]
                elif scalar:
                    f = [0, A[r][N[1]], phi_u, 0]
                elif beta != 1 and tau == A[beta][1]:
                    f = [0, 0, 1, 0]
                else:
                    f = [1, 0, A[phi_u][A[A[1][beta]][N[tau]]], 0]
                H = eye(4)
                H[1] = f.copy()
                H[1][1] = A[H[1][1]][1]
                y = F.mm(x, T)
                y1 = F.mm(F.mm(F.inv(H), y), H)
                F.check_type(F.mm(F.inv(x), y1), beta, tau, scalar)
                tally["promotions"] += 1
    for beta in F.nz:
        if beta == 1:
            continue
        for r in F.nz:
            s = M[r][beta]
            for tau in F.F:
                x, y = eye(3), eye(3)
                x[0] = [r, 1, 0]
                y[1] = [A[A[1][M[r][s]]][N[M[r][tau]]], s, 1]
                F.check_type(F.mm(F.inv(x), y), beta, tau)
                assert F.rank(F.sub(x, eye(3))) == F.rank(F.sub(y, eye(3))) == 1
                tally["linear_tail_edges"] += 1
            for lam in F.nz:
                if M[lam][lam] != beta:
                    continue
                x, d = eye(3), eye(3)
                x[2][2] = r
                x[1][2] = int(r == 1)
                d[1][1] = d[2][2] = lam
                d[0][2] = int(M[lam][r] == 1)
                F.check_type(d, beta, A[lam][lam], True)
                y = F.mm(x, d)
                assert F.cyclic(y) and F.rank(F.sub(y, eye(3))) == 2
                tally["linear_tail_scalar"] += 1


def companion(F, t, d):
    return [[0, F.N[d]], [1, t]]


def roots(F, t, d):
    return tuple(a for a in F.nz if F.A[a][F.M[d][F.I[a]]] == t)


def quadratic_menu(F):
    # Full enumeration of U' for each companion T. The menu keeps one
    # actual U' for every attainable nonscalar product trace.
    A, M, N = F.A, F.M, F.N
    Ulist = []
    for a, b, c, d in product(F.F, repeat=4):
        z = A[M[a][d]][N[M[b][c]]]
        if z and (a != d or b or c):
            Ulist.append((z, A[a][d], a, b, c, d))
    assert len(Ulist) == (F.q**2-1)*(F.q**2-F.q)-(F.q-1)
    menu = {}
    for t, delta in product(F.F, F.nz):
        tbl = defaultdict(dict)
        for beta, tau, a, b, c, d in Ulist:
            h = M[N[delta]][c]
            j = A[b][M[t][d]]
            if h != j or d or A[a][M[t][c]]:
                tbl[beta, tau].setdefault(A[h][j], (a, b, c, d))
        menu[t, delta] = tbl
    return menu


def linear_extension(F, T, U, beta, tau, scalar):
    S = F.mm(T, U)
    x = block(T, T, [[0, 0], [0, 0]])
    # Search all F if necessary. Minimal polynomial degree 4 checks cyclicity.
    for a, b, c, d in product(F.F, repeat=4):
        H = [[a, b], [c, d]]
        y = block(S, T, H)
        if F.rank(F.sub(y, x)) == 2 and F.cyclic(y):
            F.check_type(F.mm(F.inv(x), y), beta, tau, scalar)
            tally["cyclic_extensions"] += 1
            return
    raise AssertionError((F.q, T, U))


def check_quadratic(F, menu):
    A, M, N = F.A, F.M, F.N
    for (t, delta), tbl in menu.items():
        rr = roots(F, t, delta)
        T = companion(F, t, delta)
        for beta, tau in product(F.nz, F.F):
            opts = tbl[beta, tau]
            if len(rr) == 2:
                assert len(opts) == F.q
            elif len(rr) == 1:
                assert set(F.F)-{M[tau][rr[0]]} <= opts.keys()
            else:
                assert len(opts) >= F.q-2
            if beta == 1:
                if tau != A[1][1]:
                    if not rr and t == 0 and tau == N[A[1][1]]:
                        assert any(z != 0 and roots(F, z, delta) for z in opts)
                    else:
                        assert t in opts
                continue
            tally["trace_menus"] += 1
            if F.q <= 5 or (F.q <= 9 and tau == A[beta][1] and not rr):
                for z, (a, b, c, d) in opts.items():
                    U = [[a, b], [c, d]]
                    assert det2(F, U) == beta and not isscalar(U) and A[a][d] == tau
                    S = F.mm(T, U)
                    assert not isscalar(S) and A[S[0][0]][S[1][1]] == z
                    linear_extension(F, T, U, beta, tau, False)
        for lam in F.nz:
            if M[lam][lam] != 1:
                linear_extension(F, T, F.scale(lam, eye(2)), M[lam][lam], A[lam][lam], True)


def special(F):
    X = jordan(6, (1, 2), (3, 4), (5, 6))
    C = jordan(6, (2, 3), (4, 5), (2, 4))
    assert F.ranks(C) == [2, 1, 0] and F.ranks(F.mm(X, C)) == [5, 4, 3, 2, 1, 0]
    X = jordan(4, (1, 2), (3, 4))
    if F.q > 2:
        u = next(u for u in F.nz if u != F.N[1])
        C = jordan(4, (2, 3), (1, 2, u))
    else:
        C = [[(s >> i) & 1 for s in [1, 8, 5, 3]] for i in range(4)]
    assert F.ranks(C) == [2, 1, 0] and F.ranks(F.mm(X, C)) == [3, 2, 1, 0]
    for X, C, ranks in [
        (jordan(4, (1, 2), (2, 3)), jordan(4, (1, 3), (2, 4)), [2, 1, 0]),
        (jordan(4, (2, 3)), jordan(4, (1, 2), (3, 4)), [3, 2, 1, 0])]:
        assert F.ranks(C) == [2, 0] and F.ranks(F.mm(X, C)) == ranks
    for u in F.nz:
        for v in F.nz:
            C = jordan(4, (1, 3, u), (2, 4, v))
            X = jordan(4, (1, 2), (2, 3), (3, 4))
            assert F.ranks(C) == [2, 0] and F.ranks(F.mm(X, C)) == [3, 2, 1, 0]
            U = [[u, 0], [0, 1]]
            D = companion(F, F.N[v], v)
            B = F.mm(U, D)
            assert det2(F, F.sub(U, F.scale(F.N[1], B))) == u
            tally["oriented_blocks"] += 1
    for t, d in product(F.F, F.nz):
        if roots(F, t, d):
            continue
        T = companion(F, t, d)
        u = F.A[F.A[1][d]][F.N[t]]
        assert u
        y = F.mm(block(T, T, [[0]*2 for _ in range(2)]), jordan(4, (1, 2, u), (2, 3)))
        assert F.cyclic(y)
        # A traceless semilinear map z -> b z^q is a scalar multiplication by b
        # following Frobenius. In the power basis, theta^q = t-theta.
        B0 = [[1, t], [0, F.N[1]]]
        dets = set()
        for a, b in product(F.F, repeat=2):
            if a == b == 0:
                continue
            Y = F.sub(F.scale(a, eye(2)), F.scale(F.N[b], T))
            B = F.mm(Y, B0)
            dets.add(det2(F, B))
            assert F.mm(B, T) == F.mm(F.sub(F.scale(t, eye(2)), T), B)
        assert dets == set(F.nz)
        tally["quadratic_orientations"] += 1


if __name__ == "__main__":
    assert __debug__
    for q in [2, 3, 4, 5, 7, 8, 9, 11]:
        F = Field(q)
        promotion(F)
        special(F)
        check_quadratic(F, quadratic_menu(F))
        print("verified field", q, flush=True)
    print(dict(tally))
    print("all rank-two local checks passed")
