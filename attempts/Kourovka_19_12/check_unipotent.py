"""Integral certificates for linear_unipotent.md and finite-field replays.
Run with Python 3 and assertions enabled. No external dependencies.
"""
from itertools import combinations
from collections import Counter
from random import Random
from check_rank_two import Field, eye

TESTS = Counter()
RNG = Random(31912)
BASE = {
    (2,): (3, [(1, 2)]),
    (3,): (5, [(1, 2), (2, 4)]),
    (1, 1): (4, [(1, 3)]),
    (1, 1, 1): (6, [(1, 5), (2, 4), (2, 5)]),
    (2, 1): (5, [(1, 2), (2, 3), (1, 4)]),
    (3, 1): (6, [(1, 3), (4, 5)]),
}


def minus(X, Y):
    return [[v-w for v, w in zip(x, y)] for x, y in zip(X, Y)]


def times(X, Y):
    return [[sum(a*b for a, b in zip(x, col)) for col in zip(*Y)] for x in X]


def minor(X, rows, cols):
    if not rows:
        return 1
    return sum((-1)**i * X[rows[0]][j] * minor(X, rows[1:], cols[:i]+cols[i+1:])
               for i, j in enumerate(cols) if X[rows[0]][j])


def rank_cert(X, r):
    def minors(d):
        L = list(combinations(range(len(X)), d))
        for i in L:
            for j in L:
                TESTS["minors"] += 1
                yield minor(X, i, j)
    assert any(abs(z) == 1 for z in minors(r))
    assert all(z == 0 for z in minors(r+1))
    TESTS["integral_ranks"] += 1


def rank_profile(ks):
    return [sum(max(0, k-t+1) for k in ks) for t in range(1, max(ks)+2)]


def integral():
    for ks, (m, entries) in BASE.items():
        assert m <= 2*sum(ks)
        assert all(0 < i < j < m for i, j in entries)
        assert len({z for i, j in entries for z in (i-1, i)}) == sum(ks)
        H = [[0]*m for _ in range(m)]
        B = [[0]*m for _ in range(m)]
        for i, j in entries:
            H[i][j] = B[i-1][j-1] = 1
        # Solve (I+B)N=H-B over the integers by the terminating geometric sum.
        N = minus(H, B)
        for _ in range(m):
            N = minus(minus(H, B), times(B, N))
        assert minus(minus(H, B), times(B, N)) == N
        P = eye(m)
        for t, r in enumerate(rank_profile(ks), 1):
            P = times(P, N)
            rank_cert(P, r)
            if max(ks) >= 2 and t == max(ks):
                assert any(abs(row[-1]) == 1 for row in P)
        TESTS["initial_lists"] += 1


def lists(ks):
    count = ks.count(1)
    groups = [(k,) for k in ks if k > 1]
    if count == 1:
        groups[0] += (1,)
    elif count >= 2:
        if count % 2:
            groups.append((1, 1, 1))
            count -= 3
        groups.extend([(1, 1)]*(count//2))
    used, pairs = 0, []
    for gr in groups:
        if gr[0] == 1:
            m, E = BASE[gr]
        else:
            base = 2+gr[0]%2
            m, E = BASE[(base,)+gr[1:]]
            E = E.copy()
            for _ in range((gr[0]-base)//2):
                E.append((m, m+1))
                m += 2
        pairs.extend((used+i, used+j) for i, j in E)
        used += m
    assert used <= 2*sum(ks)
    assert len({z for i, j in pairs for z in (i-1, i)}) == sum(ks)
    return used, pairs


def parts(n, hi):
    if n == 0:
        yield ()
    for i in range(min(n, hi), 0, -1):
        for v in parts(n-i, i):
            yield (i,)+v


def companion(F, d):
    x = [[int(i == j+1) for j in range(d)] for i in range(d)]
    for i, row in enumerate(x):
        row[-1] = RNG.choice(F.nz if i == 0 else F.F)
    return x


def replay(F, ks):
    m, pairs = lists(ks)
    # Test both the minimum window with its end vector and extra columns.
    for n in [m+1, 2*sum(ks)+4]:
        x = companion(F, n)
        A = eye(n)
        for i, j in pairs:
            A[i][j] = 1
        y = F.mm(F.mm(F.inv(A), x), A)
        d = F.mm(F.inv(x), y)
        assert F.ranks(d) == rank_profile(ks)
        TESTS["full_commutators"] += 1


def merge(F, ks, d):
    # Any companion polynomial works for the local cyclicity assertion.
    r = sum(ks)
    T = companion(F, d)
    n = d*(r+1)
    x = [[0]*n for _ in range(n)]
    C = eye(n)
    breaks = {sum(ks[:i]) for i in range(1, len(ks))}
    for i in range(r+1):
        for j in range(d):
            x[d*i+j][d*i:d*(i+1)] = T[j].copy()
        if i < r:
            C[d*(i+1)-1-int(i in breaks)][d*(i+2)-1] = 1
    assert F.ranks(C) == rank_profile(ks)
    Y = F.mm(x, C)
    assert F.cyclic(Y)
    TESTS["merged_companions"] += 1


def primary_block(F, modulus, j):
    # Bases in ascending powers of p, then ascending powers of t in each layer.
    # The block companion has the next-layer constant at each link.
    d = len(modulus)-1
    n = j*d
    X = [[0]*n for _ in range(n)]
    for z in range(j):
        for i in range(d-1):
            X[z*d+i+1][z*d+i] = 1
        for i in range(d):
            X[z*d+i][z*d+d-1] = F.N[modulus[i]]
        if z < j-1:
            X[z*d+d][z*d+d-1] = 1
    u = d*(j//2)
    v = F.inv(X)
    a = next(k for k in range(u, u+d) if v[k][u])
    f = [0]*n
    f[a] = F.I[v[a][u]]
    return X, u, f


def sylvester(F, first, second):
    X, u, _ = first
    Y, _, f = second
    m, n = len(X), len(Y)
    system = []
    for i in range(m):
        for j in range(n):
            row = [0]*(m*n+1)
            for k in range(m):
                row[k*n+j] = X[i][k]
            for k in range(n):
                row[i*n+k] = F.A[row[i*n+k]][F.N[Y[k][j]]]
            row[-1] = f[j] if u == i else 0
            system.append(row)
    pivots, reduced = F.reduce(system)
    assert m*n not in pivots
    H = [[0]*n for _ in range(m)]
    for k, z in enumerate(pivots):
        H[z//n][z % n] = reduced[k][-1]
    assert F.sub(F.mm(X, H), F.mm(H, Y)) == [f if i == u else [0]*n for i in range(m)]
    TESTS["sylvester_equations"] += 1
    return H


def list_tests(F):
    from check_rank_two import roots
    ir = next((d, F.N[t], 1) for d in F.nz for t in F.F if not roots(F, t, d))
    pols = [(F.N[a], 1) for a in F.nz[:2]] + [ir]
    blocks = {(p, j): primary_block(F, p, j) for p in pols
              for j in range(1, (7 if len(p) == 2 else 5))}
    def allowed(s, t):
        return s[0] != t[0] or abs(s[1]-t[1]) >= 2
    solutions = {(s, t): sylvester(F, blocks[s], blocks[t])
                 for s in blocks for t in blocks if allowed(s, t)}
    for k in range(1, 7):
        for _ in range(10):
            L = [RNG.choice(list(blocks))]
            for i in range(k):
                L.append(RNG.choice([t for t in blocks if allowed(L[-1], t)]))
            n = sum(len(blocks[z][0]) for z in L)
            X, H = eye(n), eye(n)
            e = 0
            for i, z in enumerate(L):
                T = blocks[z][0]
                d = len(T)
                for a, row in enumerate(T):
                    X[e+a][e:e+d] = row
                if i < k:
                    for a, row in enumerate(solutions[z, L[i+1]]):
                        H[e+a][e+d:e+d+len(row)] = row
                e += d
            y = F.mm(F.mm(F.inv(H), X), H)
            assert F.ranks(F.mm(F.inv(X), y)) == list(range(k, -1, -1))
            TESTS["sylvester_lists"] += 1


if __name__ == "__main__":
    assert __debug__
    integral()
    for q in (2, 3, 4, 5, 7, 9):
        F = Field(q)
        list_tests(F)
        for r in range(2, 11):
            for ks in parts(r, r):
                replay(F, ks)
                if r <= 6:
                    for d in (2, 3, 4):
                        merge(F, ks, d)
        print("verified field", q, flush=True)
    print(dict(TESTS))
    print("all unipotent checks passed")
