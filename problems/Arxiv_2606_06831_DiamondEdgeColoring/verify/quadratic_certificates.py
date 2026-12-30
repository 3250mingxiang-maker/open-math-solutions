"""Exact certificates for the three-edge path and the layer cut in solution.md.

Each certificate subtracts squares, nonnegative products and vanishing
terms from a quadratic form that would be nonpositive in a bad configuration.
Every coefficient of the remainder must be strictly positive. The tables are
rational witnesses. Replaying them requires only the Python standard library.
"""
from fractions import Fraction as Q
from itertools import combinations

# Each table entry denotes the indicated integer divided by DEN.
# Path masks run from 1 to 15. The last coordinate, when present, is the unit.
DEN = 100000

WEIGHTS = (36664, 26672, 36664)
BASE = (0, 14268, 36664, 14268, 0, 63148, 51767, 0, 35537, 0, 21347, 36664, 21347, 51767, 24679)
RESERVED = (0, 7626, 0, 7626, 31219, 14241, 21562, 0, 1, 31219, 31995, 0, 31995, 21562, 95944)
TWO_STEP = (
    (0, 0, 0, 12601, 1304, 22434, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 12601, 0, 0, 0, 22434, 0, 0, 0, 1304, 0, 0, 0, 0, 0, 0),
)
STAR = (
    (1473, -4059, 0, 5427, 13225, 13433, 21315, 7585, 0, 17790, 23072, 2366, 2894, 16798, 15182, 0),
    (-13728, -1368, -2366, 0, -15614, -13433, -15266, 4670, 0, -15401, -25965, 0, -1, -22847, -15182, 0),
    (4670, 0, 0, -1368, -15401, -13433, -22847, -13728, 0, -15614, -1, -2366, -25965, -15266, -15182, 0),
    (7585, 5427, 2366, -4059, 17790, 13433, 16798, 1473, 0, 13225, 2894, 0, 23072, 21315, 15182, 0),
)
PATH_SQUARES = (
    (14629, 78, -15202, -78, -6218, 0, 20085, -14629, 0, 6218, -6099, 15202, 6099, -20085, 0, 0),
    (8432, 197, -23574, 197, -16807, 8309, 11383, 8432, -14142, -16807, -16913, -23574, -16913, 11383, 37648, -8807),
    (-9569, -16019, 2336, 16019, 10665, 0, 26539, 9569, 0, -10665, 47543, -2336, -47543, -26539, 0, 0),
    (-5466, -2387, 7953, -2387, -12860, -40582, -12588, -5466, 17311, -12860, 39088, 7953, 39088, -12588, 60501, 5798),
    (-8147, -1024, -6562, -1024, -7214, 11866, 602, -8147, -6758, -7214, -10377, -6562, -10377, 602, 7143, 141011),
)

BALANCE = (-14425, -19944, 1050, 26673, -60086, -43708, -31312, 12673, 4, 17817, 14349, -18923)
CROSS = (
    (0, 0, 0, 0, 0, 0, 78894, 1, 0, 1, 0, 0, 0, 80740),
    (0, 8260, 0, 0, 43882, 0, 0, 0, 79579, 26853, 1903, 0, 80740, 0),
)
CUT_SQUARES = (
    (36892, -8018, -18651, 15335, -6331, 16290, -19777, 6071, -12189, 5185, 13042, 11012),
    (-31881, 17403, -25934, 13446, -7079, 37411, -3867, -16129, 835, 40411, -15754, -84),
    (12535, -31172, 16710, 48051, 49011, 17616, -10125, -29237, 39326, -8978, -14817, -37948),
    (-6893, -67258, -36880, -55559, 31538, 34501, 47557, 34198, 51670, 26752, 45300, 13622),
)


def dot(a, b):
    return Q(sum(i * j for i, j in zip(a, b, strict=True)), DEN)


def path_gap(x):
    """Lower minus upper bound on twice the weighted closed counts."""
    n, unit = x[:15], x[15]

    def count(mask):
        return sum(n[i - 1] for i in range(1, 16) if i & mask == mask)

    stars = [count(1 << k) for k in range(4)]
    M = Q(sum(stars), 4)
    d = M - unit
    ends = count(9)
    gap = M * d + 2 * unit**2
    gap -= d * dot(BASE, n) + (d + M / 4 - ends) * dot(RESERVED, n)

    # Oriented edges. Subtract the part not already covered by endpoint prices.
    for i, ni in enumerate(n):
        for j, nj in enumerate(n):
            hits = []
            for k in range(3):
                mask = 3 << k
                positions = ((i + 1) & mask).bit_count() + ((j + 1) & mask).bit_count()
                hits.append(int(positions >= 3))
            price = Q(BASE[i] + RESERVED[i] + BASE[j] + RESERVED[j], 2 * DEN)
            remainder = max(0, dot(WEIGHTS, hits) - price)
            gap -= remainder * ni * (nj - (unit if i == j else 0))

    for k, row in enumerate(TWO_STEP):
        gap -= dot(row, x) * (count(5 << k) - Q(161, 500) * M)
    for k, row in enumerate(STAR):
        gap -= dot(row, x) * (stars[k] - M)
    return gap - sum(dot(row, x)**2 for row in PATH_SQUARES)


def cut_gap(x):
    """Loss lower bound minus the relaxed budget for a straddling edge."""
    w, p, q = x[:4], x[4:8], x[8:]
    t = Q(sum(p) + sum(q), 2)
    M = sum(w) + t
    s, v, c, r = w
    a, b, j, k = (p[i] + q[i] for i in range(4))
    gap = (s * (j + k) + v * (Q(59, 200) * M - s - a + k)
           + c * (M / 4 + a) + r * (s + v + 2 * (a + b) - t))
    gap -= t * (M - Q(15, 8) * t)

    def score(y):
        return y[0] + y[1] + Q(y[2], 2)

    left = score(w) + score(p) - Q(3, 5) * M
    right = Q(3, 5) * M - score(w) - score(q)
    extended = (*x, left, right)
    gap -= dot(CROSS[0], extended) * left + dot(CROSS[1], extended) * right
    gap -= dot(BALANCE, x) * (sum(p) - sum(q))
    return gap - sum(dot(row, x)**2 for row in CUT_SQUARES)


def coefficients(form, dim):
    """Recover every coefficient of a homogeneous degree-two polynomial."""
    basis = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    diagonal = [form(v) for v in basis]
    yield from diagonal
    for i, j in combinations(range(dim), 2):
        pair = tuple(a + b for a, b in zip(basis[i], basis[j], strict=True))
        yield form(pair) - diagonal[i] - diagonal[j]


def verify():
    assert DEN > 0 and len(WEIGHTS) == 3 and sum(WEIGHTS) == DEN
    assert len(BASE) == len(RESERVED) == 15
    assert len(STAR) == 4 and len(TWO_STEP) == len(CROSS) == 2
    for row in (WEIGHTS, BASE, RESERVED, *TWO_STEP, *CROSS):
        assert min(row) >= 0
    for form, dim in ((path_gap, 16), (cut_gap, 12)):
        values = list(coefficients(form, dim))
        assert len(values) == dim * (dim + 1) // 2
        assert all(isinstance(v, Q) and v > 0 for v in values), min(values)
        print("PASS", form.__name__, len(values), "positive coefficients, minimum", min(values))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
