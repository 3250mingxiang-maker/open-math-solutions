"""Independent coverage of the two outer support tables.

It enumerates the row labelings first, then expands the submitted
representatives under every middle permutation and allowable reversal.
There is no SAT dependency or generation code here.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = ("01", "23")
T = ("01", "02", "12")
F = ("013", "02", "12")
H = ("013", "023", "12")


def plans(size):
    if size == (4, 4, 4):
        return [(D, other) for other in (D, T, F, H)] + [(T, T)]
    assert size == (3, 5, 4)
    return [(T, D), (T, T)]


def parse(line):
    left, right = line.split(" | ")
    return tuple(left.split()), tuple(right.split())


def classify(x):
    result, = [kind for kind in (D, T, F, H) if tuple(map(len, kind)) == tuple(map(len, x))]
    return result


def table_file(size):
    return HERE / ("marks-" + "".join(map(str, size)) + ".txt")


@lru_cache(maxsize=None)
def actions(kind):
    moves = set()
    positions = {(e, r): (i, j) for i, e in enumerate(kind) for j, r in enumerate(e)}
    for perm in permutations("0123"):
        if kind != D and perm[3] != "3":
            continue
        image = str.maketrans("0123", "".join(perm))
        moved = {e: "".join(sorted(e.translate(image))) for e in kind}
        if set(moved.values()) != set(kind):
            continue
        moves.add(tuple(tuple(positions[moved[e], r.translate(image)] for r in e) for e in kind))
    return sorted(moves)


@lru_cache(maxsize=None)
def key(kind, words):
    return min(tuple("".join(words[i][j] for i, j in e) for e in move) for move in actions(kind))


@lru_cache(maxsize=None)
def sides(kind, n, m):
    out = {}
    count = 0
    letters = "01234"[:m]
    choices = [[v for v in map("".join, product(letters, repeat=len(e))) if len(set(v)) == len(e)]
               for e in kind]
    for words in product(*choices):
        cells = [(int(r), b) for e, t in zip(kind, words, strict=True) for r, b in zip(e, t, strict=True)]
        if len(set(cells)) < len(cells):
            continue
        if n == 3 and len(set(map(frozenset, words))) != 3:
            continue
        count += 1
        normalized = key(kind, words)
        if normalized != words:
            continue
        free = [set(letters) for _ in range(n)]
        for i, b in cells:
            free[i].remove(b)
        out[words] = tuple(map(frozenset, free))
    return count, out


def fits(x, free):
    for label in x:
        positions = [i for i, letters in enumerate(free) if set(label) <= letters]
        if not positions or (len(label) == 3 and len(positions) < 2):
            return False
    return True


def universe(size, left, right):
    l, m, r = size
    a, first = sides(left, l, m)
    b, last = sides(right, r, m)
    good = set()
    for x, lx in first.items():
        for y, ry in last.items():
            if fits(x, ry) and fits(y, lx):
                good.add((x, y))
    return a * b, good


def cover(size, raw, report=True):
    l, m, r = size
    chosen = [(parse(line)) for line in raw]
    kinds = Counter((classify(x), classify(y)) for x, y in chosen)
    assert set(kinds) == set(plans(size))
    alphabet = "01234"[:m]
    mappings = [str.maketrans(alphabet, "".join(p)) for p in permutations(alphabet)]
    for left, right in plans(size):
        total, needed = universe(size, left, right)
        original = len(needed)
        for x, y in chosen:
            if (classify(x), classify(y)) != (left, right):
                continue
            assert (x, y) in needed
            orbit = set()
            for action in mappings:
                a = key(left, tuple(e.translate(action) for e in x))
                b = key(right, tuple(e.translate(action) for e in y))
                orbit.add((a, b))
                if left == right and l == r:
                    orbit.add((b, a))
            assert orbit <= needed
            needed -= orbit
        assert not needed
        if report:
            print(size, ",".join(left), ",".join(right), "row labelings", total,
                  "feasible after row symmetry", original, "tables", kinds[left, right])
    if report:
        print("PASS", size, len(chosen), "tables", sha256(table_file(size).read_bytes()).hexdigest())


def controls(size, data):
    m = size[1]
    # A corrupted first label, a missing case and a repeated case must fail.
    wrong = list(data)
    wrong[0] = str(m) + wrong[0][1:]
    for attempt in (wrong, data[1:], [data[0], *data]):
        try:
            cover(size, attempt, False)
        except (AssertionError, ValueError):
            continue
        raise RuntimeError("invalid mark list accepted")
    print("PASS", size, "three coverage controls")


if __name__ == "__main__":
    for sizes in [(4, 4, 4), (3, 5, 4)]:
        tables = table_file(sizes).read_text(encoding="ascii").splitlines()
        cover(sizes, tables)
        controls(sizes, tables)
