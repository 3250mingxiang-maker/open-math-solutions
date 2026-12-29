"""Check the simultaneous-window construction of linear_unipotent.md."""
from collections import Counter
from random import Random
from check_rank_two import Field, eye
from check_unipotent import parts, rank_profile

stats, rng = Counter(), Random(191223)


def check(f, ks, mode):
    r = sum(ks)
    odd, d = r % 2, (r+1)//2
    # Make the same window length in each run. Repetitions of an
    # identical companion are allowed, including over F_2.
    b = 3+odd
    n = b*r + (2 if mode == 2 else 0)
    x = [[0]*n for _ in range(n)]
    start = 0
    base = [1]+[rng.choice(f.F) for _ in range(b-1)]
    while start < n:
        size = (n-start if mode == 2 else b)
        for i in range(size-1):
            x[start+i+1][start+i] = 1
        for i in range(size):
            x[start+i][start+size-1] = base[i] if mode == 0 else rng.choice(f.F if i else f.nz)
        start += size
    A, B = ([[0]*d for _ in range(d)] for _ in range(2))
    W, U = iter(range(odd, d)), iter(range(d-odd))
    extra = next(i for i, k in enumerate(ks) if k % 2) if odd else None
    first = rng.randrange(2)
    for i, k in enumerate(ks):
        m = k-int(i == extra)
        chain = []
        for j in range(m):
            typ = (first+j) % 2
            chain.append((typ, next(U if typ else W)))
        first = (first+m) % 2
        if i == extra:
            chain.append((2, -1))
        # Each basis vector is sent to the one preceding it within its chain.
        for (p, a), (q, j) in zip(chain, chain[1:]):
            if p == 1:
                assert q != 1
                A[a][0 if q == 2 else j] = f.N[1] if q == 2 else 1
            else:
                assert q != 0
                B[a][d-1 if q == 2 else j] = f.N[1]
    assert list(W) == list(U) == []
    if odd:
        assert not any(A[-1]) and not any(B[0])

    F = [[0]*n for _ in range(d)]
    for i in range(d-odd):
        for j in range(d):
            F[i][b*j] = A[i][j]
            F[i][b*j+2] = B[i][j]
        # For the first pad in odd rank, use a three-dimensional
        # reversal matrix for f_1, f_1 x, f_1 x^2.
        F[i][b*(d+i)+1+int(odd and i == 0)] = 1
    if odd:
        for j in range(d):
            F[0][b*j+3] = B[-1][j]
        F[-1] = f.mm([F[0]], x)[0]
    assert all(not row[b*j+1] for row in F for j in range(d))
    assert f.rank(F+f.mm(F, x)) == r
    assert [[row[b*j] for j in range(d)] for row in F] == A
    assert [[row[b*j+2] for j in range(d)] for row in F] == B

    H = eye(n)
    for i in range(d):
        p = b*i+1
        H[p] = [f.A[a][z] for a, z in zip(H[p], F[i])]
    y = f.mm(f.inv(H), f.mm(x, H))
    g = f.mm(f.inv(x), y)
    assert f.ranks(g) == rank_profile(ks), (f.q, ks, mode)
    stats["odd" if odd else "even"] += 1
    stats[("identical", "separate", "consecutive")[mode]] += 1


if __name__ == "__main__":
    assert __debug__
    for q in (2, 3, 4, 5, 7, 9):
        field = Field(q)
        for r in range(2, 12):
            for ks in parts(r, r):
                for m in range(3):
                    check(field, ks, m)
        print("verified field", q, flush=True)
    print(dict(stats))
    print("all simultaneous-window checks passed")
