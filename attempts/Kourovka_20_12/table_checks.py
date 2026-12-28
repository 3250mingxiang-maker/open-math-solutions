"""Audit the actual word substitutions, TABLE exclusions and streamed DIMACS.

The checker builds its own grid from strings of digits and works with
byte-encoded letters throughout. It uses the prior signed-clause checker
and does not import a SAT package or any generator.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product

from chain_audit import chain, encode
from mark_audit import classify, table_file, parse, plans
from prior_audit import Earlier, clean, factors, inv, relator

DIGESTS = {
    (4, 4, 4): "b060430ef80835d730565e9949d3f28b6c35e209baaeb3650e8faa0a06cccfa4",
    (3, 5, 4): "8ccb1b8b622b42968006783716f7ff0bc339c5fdf0d6a9f85f701eb102d282b5",
}


@lru_cache(maxsize=2)
def catalogue(size):
    blob = table_file(size).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(blob).hexdigest() == DIGESTS[size]
    return tuple(map(parse, blob.decode("ascii").splitlines()))


def orbit(pair):
    return tuple((int(len(side) == 2), tuple(map(int, side[0][:2])), tuple(map(int, side[1][:2])))
                 for side in pair)


def marks(size, pair, data):
    first, middle, last = data
    for turn in (0, 1):
        if turn == 0:
            A, B, C = first, middle, last
        else:
            A, B, C = tuple(list(map(inv, L)) for L in [last, middle, first])
        side = pair[turn]
        for rows, letters in zip(classify(side), side, strict=True):
            lifts = tuple((int(i), int(j)) for i, j in zip(rows, letters, strict=True))
            avoid = [i for i in range(len(A)) if str(i) not in rows]
            if turn == 1 and size == (3, 5, 4) and len(side) == 3:
                avoid.remove(3)
            yield A, B, C, lifts, avoid


def demanded(size, pair, data):
    promises = set()
    distinct = {relator(inv(x) + y) for L in data for x, y in combinations(L, 2)}
    for A, B, _, lifts, avoid in marks(size, pair, data):
        head, *further = [A[i] + B[j] for i, j in lifts]
        promises.update(relator(inv(w) + head) for w in further)
        distinct.update(relator(inv(A[i] + j) + head) for i in avoid for j in B)
    return promises, distinct


def evaluate(size, pair, reductions):
    assert tuple(map(classify, pair)) in plans(size)
    data = factors(*orbit(pair), size)
    for word, j in reductions:
        w = encode(word)
        assert w and w in demanded(size, pair, data)[0]
        assert type(j) is int and 0 <= j < len(w)
        u = w[j:j+1]
        assert (w + inv(w)).count(u) == 1
        y = w[j+1:] + w[:j]
        assert u not in y and u not in inv(y)
        data = tuple([clean(t.replace(inv(u), y).replace(u, inv(y))) for t in L] for L in data)
    positives, negatives = demanded(size, pair, data)
    if (positives | {b""}) & negatives:
        return None
    return data


class Inspector(Earlier):
    separate_axes = False

    def __init__(self, stream, size, pair, inputs, special, wide=False):
        self.wide = wide
        super().__init__(stream)
        self.size, self.pair, self.inputs = size, pair, inputs
        self.extra = {int(i): derivation for i, derivation in special.items()}
        assert len(self.extra) == len(special)

    def grid(self, left, right, size):
        assert size == self.size and (left, right) == orbit(self.pair)
        return self.inputs

    def extra_step(self, facts, goal):
        if self.count not in self.extra:
            return False
        chain(facts, goal, self.extra.pop(self.count))
        return True

    def additional_marks(self):
        last = self.size == (4, 4, 4) and self.pair in (
            (("01","01"),("02","02")), (("01","01"),("23","23")))
        assert not self.wide or last
        last = last and not self.wide
        for A, B, C, lifts, avoid in marks(self.size, self.pair, self.inputs):
            p, *other = [A[i] + B[j] for i, j in lifts]
            for x in other:
                self.expect(self.equal(p, x))
            for row in avoid:
                for b in B:
                    self.expect(-self.equal(p, A[row] + b))
            hits = []
            for k in range(len(C)):
                flag = self.fresh()
                hits.append(flag)
                for i, j, h in product(range(len(A)), range(len(B)), range(len(C))):
                    if h != k:
                        self.expect(-flag, -self.equal(A[i] + B[j] + C[h], p + C[k]))
            if len(lifts) == 3 or last:
                assert self.size == (4, 4, 4)
                self.at_least_two(hits)
            else:
                self.expect(*hits)
            if last:
                candidates = []
                for r in avoid:
                    flag = self.fresh()
                    candidates.append(flag)
                    for i, j, k in self.cells:
                        if i == r:
                            continue
                        a = A[i] + B[j]
                        identical = self.equal(p, a)
                        contains = [self.equal(A[r]+b, a) for b in B]
                        alternatives = [self.equal(x+y+z, a+C[k]) for x in A
                                        for y in B for z in C if z != C[k]]
                        self.expect(-flag, identical, *contains, *alternatives)
                self.expect(*candidates)
        if self.wide:
            choices = []
            for L, M, _ in (self.forward, self.backward):
                for rows in ("012", "013", "023", "123"):
                    i, j, k = map(int, rows)
                    for a, b, c in product(range(4), repeat=3):
                        if len({a,b,c}) != 3:
                            continue
                        flag = self.fresh()
                        choices.append(flag)
                        self.expect(-flag, self.equal(L[j]+M[b], L[i]+M[a]))
                        self.expect(-flag, self.equal(L[k]+M[c], L[i]+M[a]))
            assert len(choices) == 192
            self.expect(*choices)
        for A, B, _ in [self.forward, self.backward]:
            for col_rows in [False, True]:
                m, n = (len(B), len(A)) if col_rows else (len(A), len(B))

                def cell(i, j):
                    return A[j] + B[i] if col_rows else A[i] + B[j]

                for row in range(m):
                    witnesses = {}
                    for j in range(n):
                        for i in range(row + 1, m):
                            g = self.fresh()
                            witnesses[i, j] = g
                            for k in range(n):
                                self.expect(-self.equal(cell(i, k), cell(row, j)), g)
                    for j, k in combinations(range(n), 2):
                        for others in combinations(range(row + 1, m), n - 2):
                            self.expect(*(-witnesses[i, b] for i in others for b in (j, k)))


def inspect_table(size, index, reductions, extra, dimacs=None, wide=False):
    pair = catalogue(size)[index]
    data = evaluate(size, pair, reductions)
    if data is None:
        assert dimacs is None and not extra
        return None
    assert dimacs is not None
    with dimacs.open(encoding="ascii") as stream:
        check = Inspector(stream, size, pair, data, extra, wide)
        counters = check.check(orbit(pair), size)
    assert not check.extra and sum(counters.values()) == check.m
    return check.n, check.m, counters, sha256(dimacs.read_bytes()).hexdigest()


def negative_controls(size, index, reductions, extra, dimacs, wide=False):
    pair = catalogue(size)[index]
    data = evaluate(size, pair, reductions)
    assert data
    altered = [*reductions, ([1, -1], 0)]
    try:
        evaluate(size, pair, altered)
    except AssertionError:
        pass
    else:
        raise AssertionError("unsound elimination accepted")
    original = dimacs.read_text(encoding="ascii").splitlines()
    for line in (1, 2, len(original) - 1):
        changed = original.copy()
        fields = changed[line].split()
        fields[0] = str(-int(fields[0]))
        changed[line] = " ".join(fields)
        try:
            Inspector(changed, size, pair, data, extra, wide).check(orbit(pair), size)
        except (AssertionError, ValueError, KeyError):
            continue
        raise AssertionError("corrupt signed clause accepted")
