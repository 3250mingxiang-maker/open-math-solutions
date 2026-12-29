"""Local checks for large_alternating.md. Standard-library Python, one thread.

No probabilistic inference is used. Tests with a seed are examples with actual
permutations. These tests do not assert the unspecified asymptotic thresholds.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import accumulate
from random import Random
from bisect import bisect_right, bisect_left

rng = Random(191203)
tally = Counter()


def mul(x, y):
    return [x[i] for i in y]


def inv(x):
    r = [None]*len(x)
    for i, v in enumerate(x):
        assert r[v] is None
        r[v] = i
    return r


def ctype(x):
    used = bytearray(len(x))
    sizes = []
    for i in range(len(x)):
        if used[i]:
            continue
        a = i
        n = 0
        while not used[a]:
            used[a] = 1
            n += 1
            a = x[a]
        assert a == i
        sizes.append(n)
    return sorted(sizes, reverse=True)


def perm(blocks):
    x = [None]*sum(map(len, blocks))
    for b in blocks:
        assert b
        for a, v in zip(b, b[1:]+b[:1]):
            assert x[a] is None
            x[a] = v
    return x


def std(L):
    t = 0
    out = []
    for k in L:
        out.append(list(range(t, t+k)))
        t += k
    return out


def swap_right(x, u, v):
    x[u], x[v] = x[v], x[u]


def swap_left(x, u, v):
    i, j = x.index(u), x.index(v)
    swap_right(x, i, j)


def degree(cap, total, parity, marked):
    a = [3 if i in marked else 1 for i in range(len(cap))]
    if parity:
        a = [z+(b-z)%2 for b, z in zip(cap, a)]
    assert all(u <= v for u, v in zip(a, cap))
    need = total - sum(a)
    assert need >= 0
    order = list(range(len(cap)))
    rng.shuffle(order)
    for i in order:
        w = min(cap[i]-a[i], need)
        if parity:
            w -= w % 2
        a[i] += w
        need -= w
    assert not need
    return a


def tree_degrees(u, v):
    a, b = u.copy(), v.copy()
    p, q = len(a), len(b)
    edges = set()
    while p > 1 and q > 1:
        if 1 in a:
            i = a.index(1)
            j = next(j for j, e in enumerate(b) if e > 1)
            p -= 1
        else:
            j = b.index(1)
            i = next(i for i, e in enumerate(a) if e > 1)
            q -= 1
        edges.add((i, j))
        a[i] -= 1
        b[j] -= 1
    edges.update((i, j) for i, z in enumerate(a) if z for j, w in enumerate(b) if w)
    return edges


def force_edge(E, i, j, kept):
    if (i, j) in E:
        return
    adj = {}
    for a, b in E:
        adj.setdefault(a, []).append(~b)
        adj.setdefault(~b, []).append(a)
    prev = {i: None}
    queue = deque([i])
    while ~j not in prev:
        t = queue.popleft()
        for v in adj[t]:
            if v not in prev:
                prev[v] = t
                queue.append(v)
    last = prev[~j]
    first = ~j
    while prev[first] != i:
        first = prev[first]
    w = next(~w for w in adj[i] if w != first and (i, ~w) not in kept)
    E.remove((i, w))
    E.remove((last, j))
    E.update([(i, j), (last, w)])
    assert set(kept) <= E
    tally["tree_switches"] += 1


def tree(X, C, pairs):
    p, q = len(X), len(C)
    D = sum(X)
    assert sum(C) == D and p+q <= D+1 and (D+1-p-q) % 2 == 0
    pairs = list(dict.fromkeys(pairs))
    if not pairs:
        par_x = p <= q
        return tree_degrees(degree(X, p+q-1, par_x, ()),
                            degree(C, p+q-1, not par_x, ())), par_x
    assert 30*D <= 100*p <= 42*D and 100*sum(u > 1 for u in X) <= 3*D
    assert q <= D//2 + 1 and all(X[i] >= 6 for i, _ in pairs)
    if q == 1:
        return {(i, 0) for i in range(p)}, False
    assert len({j for _, j in pairs}) == len(pairs) <= 2
    par_x = q*10 >= D
    b = degree(C, p+q-1, not par_x, ())
    if q <= 4:
        assert not par_x
        center = pairs[0][0]
        E = {(center, j) for j in range(q)}
        free = set(range(p)) - {center}
        if len(pairs) == 2 and pairs[1][0] != center:
            v, w = pairs[1]
            free.remove(v)
            if b[w] == 1:
                h = next(z for z in range(q) if b[z] > 1)
                E.remove((center, w))
                E.add((v, h))
                tally["star_leaf_reroutes"] += 1
            E.add((v, w))
        deg = Counter(j for _, j in E)
        for j in range(q):
            for _ in range(b[j] - deg[j]):
                E.add((free.pop(), j))
        assert not free
        return E, False
    a = degree(X, p+q-1, par_x, {i for i, j in pairs})
    # Randomise the tree labels before the switches, then restore them.
    px, pc = list(range(p)), list(range(q))
    rng.shuffle(px)
    rng.shuffle(pc)
    E = {(px[u], pc[v]) for u, v in
         tree_degrees([a[i] for i in px], [b[j] for j in pc])}
    for k, (i, j) in enumerate(pairs):
        force_edge(E, i, j, pairs[:k])
    return E, par_x


def insert(P, a):
    P.append(P[a])
    P[a] = len(P)-1


def face(X, C, pairs=()):
    """Realise the one-face lemma, with the indicated incidences."""
    D = sum(X)
    E, par_x = tree(X, C, pairs)
    assert len(E) == len(X)+len(C)-1 and set(pairs) <= E
    idx = {edge: i for i, edge in enumerate(sorted(E))}
    black = [[] for _ in X]
    white = [[] for _ in C]
    for (a, b), w in idx.items():
        black[a].append(w)
        white[b].append(w)
    if not par_x:
        X, C, black, white = C, X, white, black
    x, c = perm(black), perm(white)
    assert ctype(mul(x, c)) == [len(x)]
    spare = [b for b, k in enumerate(C) for _ in range(k-len(white[b]))]
    rng.shuffle(spare)
    for i, size in enumerate(X):
        z = size-len(black[i])
        assert z >= 0 and not z % 2
        for _ in range(z//2):
            a = black[i][0]
            e = len(x)
            insert(x, a)
            insert(c, white[spare.pop()][0])
            assert len(ctype(mul(x, c))) == 2
            b = white[spare.pop()][0]
            insert(c, b)
            insert(x, a)
            if len(ctype(mul(x, c))) != 1:
                # Move the last insertion to the other black corner.
                x[a] = x.pop()
                insert(x, e)
            assert ctype(mul(x, c)) == [len(x)]
    assert not spare and len(x) == D
    assert ctype(x) == sorted(X, reverse=True)
    assert ctype(c) == sorted(C, reverse=True)
    if not par_x:
        x, c = c, x
    assert ctype(mul(x, c)) == [D]
    for i, j in pairs:
        w = idx[i, j]
        for P, k in ((x, len(black[i]) if par_x else len(white[i])),
                     (c, len(white[j]) if par_x else len(black[j]))):
            u = P[w]
            count = 1
            while u != w:
                u = P[u]
                count += 1
            assert count >= k
        # Check the cycles carrying the original labelled intersections.
        for P, col, index in ((x, 0, i), (c, 1, j)):
            S = {w}
            v = P[w]
            while v != w:
                S.add(v)
                v = P[v]
            assert all(r in S for key, r in idx.items() if key[col] == index)
    return x, c, [idx[ij] for ij in pairs]


@lru_cache(None)
def parts(n, hi=None, lo=1):
    if n == 0:
        return ((),)
    if hi is None:
        hi = n
    return tuple((i,)+p for i in range(min(n, hi), lo-1, -1)
                 for p in parts(n-i, i, lo))


def reservations():
    # All decreasing lists of moved target lengths through mass 34.
    for m in range(2, 35):
        for mu in parts(m, None, 2):
            t = len(mu)
            if (m-t) % 2:
                continue
            blocks = std(mu)
            marks = [w[0] for w in blocks]
            c = perm(blocks)
            outputs = set()
            for chunks in parts(t):
                if (t-len(chunks)) % 2:
                    continue
                x = list(range(m))
                i = 0
                sums = []
                for h in chunks:
                    points = marks[i:i+h]
                    for v, w in zip(points, points[1:]+points[:1]):
                        x[v] = w
                    sums.append(sum(mu[i:i+h]))
                    i += h
                out = tuple(ctype(mul(x, c)))
                assert tuple(sums) == out and out not in outputs
                outputs.add(out)
                j = 0
                back = []
                for z in out:
                    start = j
                    while z > 0:
                        z -= mu[j]
                        j += 1
                    assert z == 0
                    back.append(j-start)
                assert tuple(back) == chunks
                tally["reservations"] += 1
            tally["moved_targets"] += 1


def elementary_and_chains():
    for j in range(2, 101):
        for b in (2, 3, 4):
            width = j*b
            x = perm(std([j]*b))
            sets = std([b]*j)
            # c(0)=x^{-1}(0)
            h, k = divmod(j-1, b)
            sets[0][1], sets[h][k] = sets[h][k], sets[0][1]
            c = perm(sets)
            y = mul(x, c)
            assert y[0] == 0
            pred = inv(c)[0]
            assert pred
            l = 1
            w = y[pred]
            while w != pred:
                w = y[w]
                l += 1
            R = ctype(y)
            R.remove(1)
            R.remove(l)
            X, C = [], []
            for u in range(1, 18):
                off = len(X)
                X.extend(t+off for t in x)
                C.extend(t+off for t in c)
                if off:
                    old = mul(X, C)
                    pre = inv(C)
                    swap_right(old, pre[0], pre[off])
                    swap_right(old, 0, off)
                    swap_right(C, 0, off)
                    swap_left(C, 0, off)
                    assert inv(C)[0] == pre[off]
                    assert mul(X, C) == old
                assert ctype(X) == [j]*(b*u) and ctype(C) == [b]*(j*u)
                assert ctype(mul(X, C)) == sorted([u, l*u]+R*u, reverse=True)
                tally["marked_products"] += 1


def one_face_tests():
    for D in range(1, 15):
        for X in parts(D):
            for C in parts(D):
                h = D+1-len(X)-len(C)
                if h >= 0 and h % 2 == 0:
                    face(X, C)
                    tally["ordinary_products"] += 1
    for q in [1, 2, 3, 4, 5, 6, 10, 19, 20, 21, 37, 50, 66, 99, 100, 101]:
        for i in range(45):
            D = 200
            b = rng.randint(1, 6)
            p = rng.randrange(65, 80)
            if (D+1-p-q) % 2:
                p += 1
            X = [6]*b + [1]*(p-b)
            for _ in range(D-sum(X)):
                X[rng.randrange(b)] += 1
            C = [1]*q
            for _ in range(D-q):
                C[rng.randrange(q)] += 1
            if q > 1 and i % 3 == 0:
                C[0] += C[-1]-1
                C[-1] = 1
            pairs = [(0, 0), (b-1, q-1)]
            face(X, C, pairs)
            tally["incidence_products"] += 1
            if q <= 4:
                tally["incidence_q_le_4"] += 1


def clips(ends, a, b):
    return [v-u for u, v in zip([a]+ends[bisect_right(ends, a):bisect_left(ends, b)],
                                 ends[bisect_right(ends, a):bisect_left(ends, b)]+[b])]


def full_first_block():
    # Scale down B,k for testing. We check every local hypothesis used, not
    # the large-s estimates. Adjacent blocks can use the very same port.
    for case in range(64):
        B = 300
        k = rng.randrange(4, 10)
        v = [0]
        t = 2*k*B
        X0 = ([t] if case % 3 == 0 else
              [rng.randint(100, 450) for _ in range(t//100+5)])
        C0 = [[t], [2]*t, [rng.randint(2, 8) for _ in range(t//2+5)],
              [rng.randint(2, 990) for _ in range(t//2+5)]][case % 4]
        xe, ce = list(accumulate(X0)), list(accumulate(C0))
        S = set(ce)
        for i in range(1, k+1):
            v.append(rng.choice([b for b in range(306*i, 306*i+4) if b not in S]))
        rr = [0]
        X, C = [], []
        prev = None
        for i in range(k):
            M = v[i+1]-v[i]
            T = clips(ce, v[i], v[i+1])
            p = rr[-1]
            for r in sorted(range(p+195-20, p+195+21), key=lambda z: abs(z-(p+195))):
                if min(abs(r-h) for h in xe) < 6:
                    continue
                A = clips(xe, p, r)
                if (r-p-len(A)-len(T)+1) % 2 == 0:
                    break
            else:
                raise AssertionError("no admissible cut")
            rr.append(r)
            P = A+[1]*(M-(r-p))
            x, c, (u, w) = face(P, T, [(0, 0), (len(A)-1, len(T)-1)])
            off = len(X)
            X.extend(z+off for z in x)
            C.extend(z+off for z in c)
            if i:
                before = mul(X, C)
                swap_right(X, prev, off+u)
                swap_left(C, prev, off+u)
                assert mul(X, C) == before
                tally["simultaneous_joins"] += 1
            prev = off+w
            assert ctype(X) == sorted(clips(xe, 0, r)+[1]*(v[i+1]-r), reverse=True)
            assert ctype(C) == sorted(clips(ce, 0, v[i+1]), reverse=True)
            assert ctype(mul(X, C)) == sorted([b-a for a, b in zip(v[:i+1], v[1:i+2])],
                                              reverse=True)
        tally["first_blocks"] += 1


def bounded_change():
    # Reconstruct the first two histograms from the original and check
    # their projected distance after three changes at arbitrary locations.
    for _ in range(2000):
        s = rng.randint(4, 85)
        t = rng.randint(1, 2*s)
        outside = rng.randint(0, 12*s)
        A = list(range(t))
        B = list(range(t, t+outside))
        rng.shuffle(A)
        rng.shuffle(B)
        Y = A+B
        old = Counter(ctype(Y))
        assert Counter(ctype(A)) + Counter(ctype([w-t for w in B])) == old
        for __ in range(3):
            u = rng.randrange(len(Y))
            w = rng.randrange(len(Y))
            (swap_left if rng.getrandbits(1) else swap_right)(Y, u, w)
        new = Counter(ctype(Y))
        assert sum(abs(new[i]-old[i]) for i in range(1, 2*s+1)) <= 9
        assert abs(new[1]-old[1]) <= 6
        tally["restorations"] += 1


def partition_conversion():
    for u in range(0, 33):
        for f in parts(u):
            cnt = Counter(f)
            small = tuple(cnt[i] for i in range(1, 5))
            base = [h for h in f if h >= 5]
            excess = 0
            for i, n in enumerate(small, 1):
                base.extend([5*i]*(n//5))
                excess += i*(n % 5)
            for h in (0, 100):
                for parity in (0, 1):
                    r = base+[1]*h
                    D = u+h+30
                    pad = [30+excess] if (D-len(r)-1) % 2 == parity else [5, 25+excess]
                    v = sorted(r+pad)
                    assert sum(v) == D and (D-len(v)) % 2 == parity
                    assert v.count(1) == h and all(i == 1 or 5 <= i <= 70 for i in v)
                    seen = Counter(v)
                    seen.subtract(Counter(pad+[1]*h))
                    for i, n in enumerate(small, 1):
                        seen[5*i] -= n//5
                        seen[i] += n
                    assert seen == cnt
                    tally["converted_partitions"] += 1


if __name__ == "__main__":
    assert __debug__
    reservations()
    elementary_and_chains()
    one_face_tests()
    full_first_block()
    bounded_change()
    partition_conversion()
    assert tally["tree_switches"] and tally["star_leaf_reroutes"]
    for label, cnt in sorted(tally.items()):
        print(label, cnt)
    print("all local checks passed")
