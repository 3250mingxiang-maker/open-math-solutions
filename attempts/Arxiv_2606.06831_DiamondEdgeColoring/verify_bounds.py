"""Exhaustive integer part of the proof in solution.md. Standard library only.

This checks necessary inequalities, not a sample of graphs. No SMT solver,
floating point, or timeout is used. A surviving tuple is NOT a graph.
"""
from itertools import product


def budget(d, t):
    return t * (d - 2 * t) - 2


def edge_types(d, mu):
    return [t for t in range(1, d // 2)
            if budget(d, t) >= mu * (d + 1 - t)]


def component_tests(d, ts):
    # A conflict with a different F-component requires at least one
    # W-vertex and at least two vertices of U outside the component.
    for t in ts:
        s = d + 1 - t
        for i in range(1, s - 1):
            for j in range(2 * t + 1):
                if i + j < 2 or 2*(2*i+j) > budget(d,t):
                    continue
                # Endpoint deficits, outside W costs, private misses
                # across the component cut in both directions.
                cost = (2*i + j + i * (d + 1 - i - j)
                        + i * (2*t - j) + (s - 2 - i) * j)
                if cost <= budget(d, t):
                    yield (t, i, j, cost, budget(d, t))


def overlap_table(d, mu, ts):
    """For u-v-z in F, list all relevant Venn parameters.

    X counts the intersection with the *F*-closed star of u. Its size
    can be up to mu smaller than the full G-neighbourhood intersection.
    If mu=0, u,z are G-nonadjacent, so l < min(a,b).
    """
    M = d + 1
    rows = {}
    for a, b in product(ts, repeat=2):
        for l in range(min(a,b) + int(mu > 0)):
            q = M - a - b + l
            for p in range(1, min(a,b)+1):
                if q*p < 2 + M*mu:
                    continue
                if mu == 0 and q*p < a+b-2*l:
                    continue
                for X in range(max(0,q+p-mu), min(M-mu,q+p)+1):
                    rows.setdefault(X, []).append((a,b,l,q,p))
    return rows



def third_layer(d, mu, ts, rows):
    """Delete impossible types simultaneously for all edges entering layer 3.

    The tuple (t,X,Y,c,h) describes zy, z in layer 2 and y in layer 3.
    For each Y, the other such edges at y must pass all the same tests.
    """
    M, T, L = d+1, max(ts), min(rows)
    if mu >= 2:
        assert L-T >= 3  # Y >= X-t
        return [0]
    strong = min((x for x in rows if any(q*j >= d+a-2*l
                  for a,b,l,q,j in rows[x])), default=M+1) if mu == 0 else 0
    # If u is not adjacent to y, the type of ux for x in C has this cap.
    T1 = max((a for a in ts if budget(d,a) >= (M-a-1)*mu + M-a-mu),
             default=0)
    candidates = [(t,X,Y,c,h) for t in ts
                  for X,Y,c in product(range(L,M+1),range(3),range(M-t-1))
                  if c <= X <= c+t and c <= Y <= c+t and X+Y-c <= M-mu
                  for h in range(mu+1) if h <= X+Y-2*c]
    trace = [len(candidates)]

    def possible(row, options):
        t,X,Y,c,h = row
        s, p = M-t, X+Y-2*c
        r = s-c-2
        T0 = T if h else T1
        if c and not T0:
            return False
        outside = max(0,M-mu-T0-c-p)
        cap_loss = p*max(0,s-c-1-T-mu)
        cmin = min(cc for xx,cc in options)
        wmin = min(cc if xx < strong else mu for xx,cc in options)
        for i in range(r+1):
            for j in range(r-i+1):
                k = r-i-j
                # Endpoints, C, and the three kinds of w in R.
                cost = (mu + max(mu,Y+j) + c*(1+outside)
                        + i*wmin + j + k*mu)
                # Missing eligible pairs into P intersect S.
                cost += max(cap_loss,Y-c+k*p+(i+j)*h)
                # Missing eligible pairs from C to P outside S.
                cost += max(0,c*(2*t-p-T0-mu+2)+i*max(0,c+cmin-Y))
                if cost <= budget(d,t):
                    return True
        return False

    while candidates:
        opts = {y:{(X,c) for _,X,Y,c,_ in candidates if Y==y} for y in range(3)}
        remaining = [row for row in candidates if possible(row,opts[row[2]])]
        assert len(remaining) < len(candidates), (d,mu,"layer 3",remaining)
        candidates = remaining
        trace.append(len(remaining))
    return trace


def fourth_layer(d, mu, ts, rows):
    M, T, L = d+1, max(ts), min(rows)
    for t in ts:
        s = M-t
        for X,Y,c in product(range(3,M+1),range(M+1),range(s-1)):
            p, r = X+Y-2*c, s-c-2
            if not (c <= X <= c+t and c <= Y <= c+t and c+p <= M-mu):
                continue
            outside = max(0,M-mu-T-c-p)
            for j in range(r+1):
                # j counts w in R with an F-neighbour in the root star.
                cost = (max(mu,X) + max(mu,Y+j) + p + c*max(mu,2+outside)
                        + (r-j)*(mu+p) + j*max(mu,1+max(0,L-p-c))
                        + max(0,c*(2*t-p-T-mu+2)))
                if cost <= budget(d,t):
                    yield (t,X,Y,c,j,cost,budget(d,t))


def volume(d, mu, ts, rows):
    """Upper bound the degree sum for each integer b_0 in Section 5."""
    M, T, L = d+1, max(ts), min(rows)
    J = max(budget(d,a)//(M-a-mu) for a in ts)
    for b in range((d-mu)*J+1):
        j = (b+d-mu-1)//(d-mu)
        cap = max(a*(d-a)-1-j*(d-a-mu) for a in ts)
        A = min(mu+(d-mu)*(T+mu), 2*cap+mu*(M-mu))
        if A < b:
            continue
        yield (d*(M-mu)-max(b,mu*(M-mu))
               + (d-mu)*((A-b)//L) + (d-3)*(b//3+mu))


def check(d, verbose=True):
    M = d+1
    initial = edge_types(d,0)
    assert not list(component_tests(d,initial)), (d,"F disconnected")
    if not initial:
        if verbose:
            print(f"d={d:2d}  no edge type")
        return
    for mu in range(d+1):
        ts = edge_types(d,mu)
        if not ts:
            continue
        assert mu <= 2
        rows = overlap_table(d,mu,ts)
        assert rows
        trace = third_layer(d,mu,ts,rows)
        bad4 = list(fourth_layer(d,mu,ts,rows))
        assert not bad4, (d,mu,"layer 4",bad4)
        top = max(volume(d,mu,ts,rows))
        assert top <= 2*d*M, (d,mu,"volume",top)
        if verbose:
            print(f"d={d:2d} mu={mu} T={max(ts)} L={min(rows):2d} "
                  f"layer3={trace} bad4=0 degree_sum<={top} limit={2*d*M}")


def check_small_exterior():
    """Section 6, last exterior estimate for d below the real inequality."""
    tested = 0
    for d in range(1,50):
        g = d*d//32
        R = d//2+1
        best = 0
        for t in range(1,d//2):
            cap = t*(d-2*t)-2*(g+1)
            if cap < 0:
                continue
            # I,J count common and private vertices outside the ball.
            # P counts private vertices in the root star. The number
            # of common vertices in that star is at least R-P.
            for I in range(1,43*d//200+1):
                for P in range(2*t+1):
                    for J in range(2*t-P+1):
                        tested += 1
                        lower = (I*(R-t)+(I-1)*P+J*max(0,R-P-1))
                        if lower <= cap:
                            best = max(best, I*(I-1)//2 + I*J)
        assert best <= g, (d,best,g)
    print(f"PASS: 1 <= d <= 49, {tested} tuples for the exterior estimate.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O, since assertions are essential.")
    for degree in range(1,19):
        check(degree)
    print("PASS: all integer cases for 1 <= d <= 18; d=0 is edgeless.")
    check_small_exterior()
