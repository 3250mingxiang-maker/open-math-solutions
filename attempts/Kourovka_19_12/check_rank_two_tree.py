"""Degree-four parent capacities for the rank-two construction.
One thread, exact integer arithmetic (units are sixths in nonscalar allocations).
Only bottom subtrees with first tail degree <= 2 have special child requests.
"""
from collections import Counter
from math import gcd
from itertools import product
from functools import lru_cache
from check_rank_two import Field, roots, quadratic_menu

totals = Counter()


def field_run(q, top_n):
    F = Field(q)
    A, M, N, I = F.A, F.M, F.N, F.I
    menu = quadratic_menu(F)
    stats = Counter()

    def pmul(P, Q):
        r = [0]*(len(P)+len(Q)-1)
        for i, a in enumerate(P):
            for j, b in enumerate(Q):
                r[i+j] = A[r[i+j]][M[a][b]]
        return tuple(r)

    def lin(a):
        return N[a], 1

    def quad(t, d):
        return d, N[t], 1

    quads = [quad(t, d) for t in F.F for d in F.nz]
    rt = {P: roots(F, N[P[1]], P[0]) for P in quads}
    irred = {P for P in quads if not rt[P]}
    powers = {}
    for P in quads:
        powers[P] = (P,) if P in irred else (lin(rt[P][0]), lin(rt[P][-1]))

    def scale(P, lam):
        return tuple(M[a][F.power(lam, len(P)-1-i)] for i, a in enumerate(P))

    @lru_cache(None)
    def info(P):
        # Only degrees 1,2 and products of two quadratics are needed.
        if len(P) == 2:
            factors = (P,)
        elif len(P) == 3:
            factors = powers[P]
        else:
            assert len(P) == 5
            Q, V = factors4[P]
            factors = powers[Q]+powers[V]
        e = gcd(q-1, *Counter(factors).values())
        h = gcd(q-1, *(i for i, x in enumerate(P) if x))
        return e, h

    @lru_cache(None)
    def weight(L):
        deg = [len(P)-1 for P in L]
        e = gcd(q-1, *(info(P)[0] for P in L))
        h = gcd(q-1, *(info(P)[1] for P in L))
        shift = sum(d*(d-1)//2 for d in deg)
        w = h*gcd(e, (q-1)//h*shift)
        assert all(d % (e*h) == 0 and w <= d for d in deg)
        return w

    factors4 = {pmul(P, Q): (P, Q) for P in quads for Q in quads}
    # At b=4, the two exceptional child degrees are 1 and 2. Generate
    # exactly the tails allowing either of these. For n=4 there is one root.
    for n in range(4, top_n+1):
        tails = set()
        if n == 4:
            tails.add(())
        for a in F.nz:
            tails.add((lin(a),)*(n-4))
        for j in range(1, (n-4)//2+1):
            k = n-4-2*j
            for P in quads:
                if not k:
                    tails.add((P,)*j)
                for a in rt[P]:
                    tails.add((P,)*j+(lin(a),)*k)
        center = gcd(q-1, n)
        for ex in range(center, q-1, center):
            beta = F.powers[ex]
            stats["slices"] += 1
            for R in tails:
                aa = F.nz if not R else ([N[R[0][0]]] if len(R[0]) == 2 else [])
                detR = 1
                for P in R:
                    detR = M[detR][N[P[0]] if len(P) == 2 else P[0]]
                Qs = quads if not R else ([R[0]] if len(R[0]) == 3 else
                     [P for P in quads if aa[0] in rt[P]])
                leaves = [{}, {}]
                scalars = [[], []]
                for side, det in enumerate((1, beta)):
                    for P in Qs:
                        if M[detR][M[P[0]][P[0]]] == det:
                            leaves[side][P] = weight((P, P)+R)
                    for a in aa:
                        if F.power(a, n) == det:
                            scalars[side].append(a)
                if not any(leaves) and not any(scalars):
                    continue
                stats["active_nodes"] += 1
                # Cubic capacity at the b=4 parent is disjoint from every PQ.
                # Count irreducible cubics with prescribed determinant by roots.
                # A cubic is reducible over a field iff it has a root.
                for side in (0, 1):
                    detopp = (beta, 1)[side]
                    b = (beta, I[beta])[side]
                    for a in scalars[side]:
                        d = M[detopp][I[M[detR][a]]]
                        assert any(all(A[M[A[M[A[x][u]][x]][v]][x]][N[d]] != 0
                                       for x in F.nz) for u, v in product(F.F, repeat=2))
                    for tau in F.F:
                        # Record the exact full-label reservations in the degree-3 nodes.
                        used = set()
                        for a in scalars[side]:
                            deg3 = (a, pmul(lin(a), quad(M[a][tau], M[M[a][a]][b])))
                            assert deg3 not in used
                            used.add(deg3)
                            # top cubic is divisible by X-a, q possible tops per side
                            assert M[detR][M[deg3[0]][N[deg3[1][0]]]] == detopp
                            stats["nonscalar_scalar_sources"] += 1
                        caps = Counter()
                        for P, w in leaves[side].items():
                            t, d = N[P[1]], P[0]
                            targets = menu[t, d][b, tau]
                            opts = [quad(v, M[d][b]) for v in targets]
                            if (not R or len(R[0]) == 2) and P not in irred:
                                opts = [Q for Q in opts if Q in irred]
                            amt = 6
                            if not R and b == N[1]:
                                amt = 2 if P in irred else 4
                            assert len(set(opts)) == len(opts)
                            assert len(opts)*amt >= 6*w, (q, n, R, b, P, w, opts)
                            for Q in opts:
                                Y = pmul(P, Q)
                                assert M[detR][Y[0]] == detopp
                                caps[Y] += amt
                                assert caps[Y] <= 6
                            stats["nonscalar_requests"] += 1
                            stats["weight_two_requests"] += (w == 2)
                            stats["shared_fractional_choices"] += (amt < 6)
                    for lam in F.nz:
                        if M[lam][lam] != b:
                            continue
                        taken = set()
                        for a in scalars[side]:
                            P = pmul(lin(a), lin(M[lam][a]))
                            assert P not in taken and leaves[1-side][P] == 1
                            taken.add(P)
                            stats["scalar_leaf_reservations"] += 1
                        # Each scalar-plane multiplier sends the b=2 nodes to
                        # exactly one b=3 label on each side, with the correct determinant.
                        for a in aa:
                            r = M[(1, beta)[side]][I[F.power(a, n)]]
                            U = pmul(lin(a), pmul(lin(M[a][lam]), lin(M[M[a][lam]][r])))
                            assert M[detR][M[a][N[U[0]]]] == detopp
                            stats["scalar_linear_transfers"] += 1
                        omitted = {pmul(lin(a), lin(M[I[lam]][a])) for a in scalars[1-side]}
                        assert omitted <= leaves[side].keys()
                        load = Counter()
                        for P, w in leaves[side].items():
                            if P in omitted:
                                continue
                            Y = pmul(P, scale(P, lam))
                            assert M[Y[0]][detR] == detopp
                            if load[Y]:
                                stats["double_use"] += 1
                            load[Y] += w
                            assert load[Y] <= weight((Y,)+R), (q, n, P, lam, Y, R)
                            stats["scalar_requests"] += 1
    print("q", q, "through", top_n, dict(stats), flush=True)
    totals.update(stats)


if __name__ == "__main__":
    assert __debug__
    for q, top in ((3, 15), (4, 15), (5, 15), (7, 12), (8, 10), (9, 12), (11, 9), (13, 8), (17, 5)):
        field_run(q, top)
    print("total", dict(totals))
    print("all degree-four capacity checks passed")
