"""Finite replays for linear_semisimple.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, product
from random import Random
from check_rank_two import Field, eye, det2

rng, tests = Random(319120), Counter()


def matrices(q):
    f = Field(q)
    two = f.A[1][1]
    choices = [v for v in f.F if v not in (two, f.N[two])]
    if two:
        choices.append(None)  # negative scalar pair

    def replay(spec, overlap, extra):
        width = 2 if overlap else 3
        d = width*len(spec) + int(overlap) + extra
        x = [[int(i == j+1) for j in range(d)] for i in range(d)]
        for i in range(d):
            x[i][-1] = rng.choice(f.F if i else f.nz)
        h = eye(d)
        for i, tau in enumerate(spec):
            j = i*width
            if tau is None:
                h[j+1][j+1] = f.N[1]
            else:
                h[j+1][j] = 1
                h[j+1][j+2] = f.A[two][f.N[tau]]
        y = f.mm(f.inv(h), f.mm(x, h))
        g = f.mm(f.inv(x), y)
        assert f.rank(f.sub(g, eye(d))) == 2*len(spec)
        for i, tau in enumerate(spec):
            j = i*width
            T = [row[j:j+2] for row in g[j:j+2]]
            assert all(row[j:j+2] == [0, 0] for row in g[:j]+g[j+2:])
            assert det2(f, T) == 1
            if tau is None:
                assert T == f.scale(f.N[1], eye(2))
            else:
                assert f.A[T[0][0]][T[1][1]] == tau
        tests["overlap" if overlap else "disjoint"] += 1

    for k in range(1, 4):
        for spec in product(choices, repeat=k):
            replay(spec, False, rng.randrange(3))
    for k in range(4, 9):
        for _ in range(15):
            replay([rng.choice(choices) for _ in range(k)], False, rng.randrange(3))
    if two:
        for k in range(1, 9):
            for e in range(3):
                replay([None]*k, True, e)


# For the local multiplicity tests use F_7, with symbols for singletons,
# J_2(a) and irreducible companions of trace 3*a and determinant a^2.
# Their discriminant is 5*a^2, a nonsquare.
def neg(s):
    return (s[0], 7-s[1])


def op(x, s, l, regs, reverse=False):
    # The switch and sign change invert each other in either order,
    # because the residual test ignores both s and -s.
    y = x.copy()
    t, a = len(regs), s[1]
    m = 2*l if s[0] == 0 else l
    y[s] -= (-m if reverse else m)
    y[neg(s)] += (-m if reverse else m)
    case = "sign_only"
    if t and s[0] == 0:
        R = Counter()
        for b in regs:
            if b == 0:
                R[(2, a)] += 1
            else:
                R[(0, a*b % 7)] += 1
                R[(0, a*pow(b, -1, 7) % 7)] += 1
        assert not R[s] and not R[neg(s)]
        i = min(y[v]//z for v, z in R.items())
        u = max((z-i*R[v] for v, z in y.items() if v[0] == 0 and v not in (s, neg(s))),
                default=0)
        if u >= t:
            case = "spare_singletons"
        elif i >= 2:
            case = "spare_companions"
        else:
            a1 = 1 if i == 0 else -1
            case = "add" if a1 == 1 else "undo"
            y[s] -= 2*t*a1
            for v, z in R.items():
                y[v] += z*a1
    if min(y.values()) < 0:
        assert reverse
        return None
    if not reverse:
        tests[case] += 1
    return +y


def enough(x, s, k):
    return (1 if s[0] == 0 else 2)*x[s] >= 5*k


def self_edge(x, l, t):
    """Direct packing search for disjoint sign swaps and cyclic pairs."""
    if l == 0:
        m = [v for s, v in x.items() if s[0] == 0] + [0]
        r = sum(v for s, v in x.items() if s[0])
        return r + min(sum(m)//2, sum(m)-max(m)) >= t
    for s in x:
        b = neg(s)
        if s > b or not x[s] or not x[b]:
            continue
        z = x.copy()
        z[s] -= 1
        z[b] -= 1
        if self_edge(z, l-1, t) or (s[0] and l >= 2 and self_edge(z, l-2, t)):
            return True
    return False

def schedules():
    symbols = list(product(range(3), range(1, 7)))
    for l in range(1, 5):
        for regs in [(), (2,), (0,), (3, 2), (2, 2), (0, 2, 3), (0, 0, 0)]:
            t, k = len(regs), l+len(regs)
            # Single-label inputs exercise all four switch branches.
            for s in symbols:
                z = Counter({s: 9*k})
                for _ in range(4):
                    y = op(z, s, l, regs)
                    assert op(y, s, l, regs, True) == z
                    tests["inverse"] += 1
                    if s[0] == 0:
                        for a in regs:
                            if a == 0:
                                z[(2, s[1])] += 1
                            else:
                                z[(0, a*s[1] % 7)] += 1
                                z[(0, pow(a, -1, 7)*s[1] % 7)] += 1
                    z[rng.choice(symbols)] += rng.randrange(3)
            # Start from the same output with two possible marks. Use all
            # ordered sign patterns up to exchanging the two marks.
            for s, b in combinations(symbols, 2):
                for pad in range(5):
                    y = Counter()
                    for v in (s, b):
                        m = l if v[0] else 2*l
                        y[v] += ((5*k+1)//2 if v[0] else 5*k) - m + pad
                        y[neg(v)] += m
                    y.update(rng.choices(symbols, k=pad))
                    x = op(y, s, l, regs, True)
                    z = op(y, b, l, regs, True)
                    if x is None or z is None or not (enough(x, s, k) and enough(z, b, k)):
                        continue
                    assert op(x, s, l, regs) == op(z, b, l, regs) == y
                    assert self_edge(x, l, t) or self_edge(z, l, t)
                    tests["two_marks"] += 1
                    tests["kinds_" + str(int(bool(s[0])) + int(bool(b[0])))] += 1


if __name__ == "__main__":
    assert __debug__
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        matrices(q)
        print("verified field", q)
    schedules()
    for key in sorted(tests):
        print(key, tests[key])
    assert all(tests[k] for k in ("add", "undo", "spare_singletons", "spare_companions",
                                   "kinds_0", "kinds_1", "kinds_2"))
    print("all semisimple local checks passed")
