"""Exact checks for the uniform proof of Wang's Conjecture 1.4.

Run with Python 3.10+ and assertions enabled. Only the standard library is
needed. All intervals are closed and contain every real point between their
endpoints. No assumption on the size of the input graph enters the tests.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

import quadratic_certificates as cert


def root_lower(x):
    """A rational lower bound. Its precision only affects subdivision."""
    assert isinstance(x, Q) and x >= 0
    scale = 10**6
    r = Q(isqrt(x.numerator * scale**2 // x.denominator), scale)
    assert 0 <= r and r**2 <= x
    return r


def product(a, b):
    """Coefficient arrays in increasing order of degree."""
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def volume_box(l, L, e, E, t):
    """Try a multiplier t on lambda in [l,L] and epsilon in [e,E].

    Return (h,lo) on success. h is an admissible bound on cost plus
    t times (gain + type). lo is a common lower bound on b.
    """
    assert all(isinstance(v, Q) for v in (l, L, e, E, t))
    assert 0 <= l <= L < 1 and 0 <= e <= E and t > 0
    rad = 4 * t * ((Q(19, 20) + e - l / 16) / (1 - l)
                   + t * (l * (l + e) / 2 + e**2))
    h = root_lower(rad) - Q(1, 10**6) + t * (1 - L) / 2
    assert (h - t * (1 - L) / 2)**2 < rad
    if h < max(Q(17, 4) + t * Q(67, 125), t + 1):
        return None
    lo = max(Q(161, 500) * (1 + e), 2 * root_lower(l * (1 + e) + 2 * e**2)) - L
    if lo <= 0 or 2 * lo < E + Q(1, 4):
        return None
    hi = 1 / (h - t)
    # For b >= hi, 1/b + t <= h suffices.
    if lo >= hi:
        return h, lo

    # Substitute b = (lo + hi*x)/(1+x). The three arrays represent
    # 1, b, b^2 after multiplication by (1+x)^2.
    one = (Q(1), Q(2), Q(1))
    lin = (lo, lo + hi, hi)
    sq = (lo**2, 2 * lo * hi, hi**2)
    # U = b * ((h - 1/b)/t - b - L). Show U >= 0 and
    # U * (7*U/8 + 2*b^2 - (E+1/4)*b)
    #     >= b^2 * (1/8 - 2*e^2 - l/2 + (1+E)*b - b^2).
    u = [(h / t - L) * j - i / t - k for i, j, k in zip(one, lin, sq, strict=True)]
    w = [Q(7, 8) * i + 2 * k - (E + Q(1, 4)) * j
         for i, j, k in zip(u, lin, sq, strict=True)]
    z = [(Q(1, 8) - 2 * e**2 - l / 2) * i + (1 + E) * j - k
         for i, j, k in zip(one, lin, sq, strict=True)]
    diff = [a - b for a, b in zip(product(w, u), product(z, sq), strict=True)]
    assert all(isinstance(x, Q) for x in (lo, hi, h, *u, *diff))
    if min(*u, *diff) < 0:
        return None
    return h, lo


def volume():
    """Bisect only when a box is not certified. Retain the exact subdivision."""
    counts = Counter()
    area = Q(0)
    max_depth = 0

    def visit(l, L, e, E, t, depth=0):
        nonlocal area, max_depth
        pair = volume_box(l, L, e, E, t)
        if pair is not None:
            counts[str(t)] += 1
            area += (L - l) * (E - e)
            max_depth = max(max_depth, depth)
            return "box", *pair
        # Unresolved boxes are fatal, never accepted on size alone.
        assert depth < 30, (l, L, e, E, t)
        if 4 * (L - l) > E - e:
            mid = (l + L) / 2
            return ("hor", visit(l, mid, e, E, t, depth + 1),
                    visit(mid, L, e, E, t, depth + 1))
        mid = (e + E) / 2
        return ("ver", visit(l, L, e, mid, t, depth + 1),
                visit(l, L, mid, E, t, depth + 1))

    trees = {"left": visit(Q(0), Q(1, 25), Q(0), Q(1, 4), Q(17, 2)),
             "right": visit(Q(1, 25), Q(43, 250), Q(0), Q(1, 4), Q(6))}
    assert area == Q(43, 1000)
    assert counts == {"17/2": 82, "6": 38} and max_depth == 11
    print("PASS volume", sum(counts.values()), "closed rectangles, max depth", max_depth,
          "by multiplier", dict(sorted(counts.items())))
    return trees


def lean_checks(path, trees):
    """Ask Lean to check agreement with the independent Python computation.

    The Lean proofs in solution.lean do not depend on these generated tests.
    For a bilinear table M, the off-diagonal coefficient is Mij + Mji.
    On the diagonal the same expression is twice the polynomial coefficient.
    """
    def tree(node):
        op, a, b = node
        if op == "box":
            return f".box ({a}) ({b})"
        return f".{op} ({tree(a)}) ({tree(b)})"

    with path.open("w", encoding="utf-8") as out:
        print("import solution\n\n/-! Compare the Python and Lean certificates. -/\n"
              "namespace DiamondReference", file=out)
        for name, form, dim in (("Path", cert.path_gap, 16), ("Cut", cert.cut_gap, 12)):
            scale = 10**10
            table = [[0] * dim for _ in range(dim)]
            values = iter(cert.coefficients(form, dim))
            for i in range(dim):
                table[i][i] = 2 * next(values) * scale
            for i, j in combinations(range(dim), 2):
                table[i][j] = table[j][i] = next(values) * scale
            assert next(values, None) is None
            assert all(v.denominator == 1 and v > 0 for row in table for v in row)
            entries = ",\n  ".join(", ".join(str(v) for v in row) for row in table)
            print(f"""
def expected{name} : Array ℤ := #[
  {entries}]

set_option maxHeartbeats 8000000 in
theorem compare{name} : ∀ i j : Diamond.{name}.I,
    Diamond.{name}.mat i j + Diamond.{name}.mat j i =
      (expected{name}[i.val * {dim} + j.val]?).getD 0 := by decide +kernel

#print axioms compare{name}""", file=out)
        for name, data in trees.items():
            print(f"\nexample : Diamond.Vol.{name} = {tree(data)} := by rfl", file=out)
        print("\nend DiamondReference", file=out)


def constants():
    """Compact arithmetic checks used in the analytic estimates."""
    # Two-step intersection and the lower bound in layer two.
    a = Q(161, 500)
    assert (2 * a - (Q(1, 2) - a))**2 < 7 * (Q(1, 2) - a)**2
    assert a - a**2 / 4 >= Q(59, 200)
    # Both quadratics in the type have negative discriminant.
    mu, tau = Q(43, 250), Q(67, 125)
    assert (1 + mu)**2 < 8 * mu and (2 + tau)**2 < 12 * tau
    # The forbidden transition across a small cut.
    assert Q(7, 32) > 2 * Q(8, 80)
    assert Q(3, 16) > Q(2, 15)
    # External conflicts. Check the quartic by equality at five distinct
    # nonzero rational points (degree <= 4 after clearing the denominator).
    for x in map(Q, range(1, 6)):
        y = 1 / (160 * x) - x / 2
        p = 1 - 12*x + 12*x**2 - 6*y + 20*x*y + y**2
        assert (160*x)**2 * p == 57600*x**4 - 230400*x**3 + 28640*x**2 - 960*x + 1
        assert 90*x - 800*x**2 - 1 == (80*x - 1) * (1 - 10*x)
    assert 27840**2 < 4 * 224640 * 870
    # Number of odd components, then number of singleton components.
    assert 16 * (Q(1, 4) - Q(1, 40) - Q(3, 32)) + Q(7, 2) > 4
    assert Q(1, 4) - Q(3, 80) - Q(5, 32) > 0
    assert Q(4, 16) + Q(6, 80) == Q(13, 40) < Q(1, 5) * (2 - Q(1, 5))
    # Low vertices in the two ranges of p/d.
    assert Q(7, 20)**2 > Q(6, 80) + Q(1, 5)**2
    assert Q(1, 4)**2 > Q(13, 40) - Q(1, 6) * (2 - Q(1, 6))
    assert Q(6, 80) < Q(1, 3)**2
    assert Q(32, 40) < 1 - Q(1, 40)
    # Even away from a maximum-degree root we can count the outside
    # common vertices at zero cost. Check all 10*19*19 triples from
    # Diamond.degree19, including a few extra triples such as t = 0.
    d = 19
    simple, general = [], []
    for t in range(10):
        for i in range(19):
            for j in range(19):
                if i + t + 2 > d + 1 or j > 2*t:
                    continue
                budget = t*(d - 2*t) - 2
                if i*(d+3+2*t-i) + j*(d-t-3*i) > budget:
                    continue
                if i + j <= d // 2 and i and i + j >= 2:
                    simple.append((t, i, j))
                if 2*i + j + i*(2*t-j) + (d-t-i)*j > budget:
                    continue
                assert i*i + 2*i*j < 4
                if i and i + j >= 2:
                    general.append((t, i, j))
    assert simple == general == [(4, 1, 1), (5, 1, 1)]
    print("PASS analytic constants and degree-19 types in every component", general)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) != 1 and not (len(sys.argv) == 3 and sys.argv[1] == "--lean-checks"):
        raise SystemExit("usage: verify_uniform.py [--lean-checks OUTPUT.lean]")
    constants()
    cert.verify()
    witnesses = volume()
    if len(sys.argv) == 3:
        lean_checks(Path(sys.argv[2]), witnesses)
