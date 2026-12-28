"""Fast discovery of cyclic overlap proofs for hard support tables.

The output of the compiled search is limited to pairs of explicit words.
The caller stores one dependency list per inference and the independent
checker replays its algebra. No native function participates in checking.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import ctypes as ct
from pathlib import Path

from relation_chain import add_witness
from small_triples import canonical, inverse
from word_oracle import encoded

lib = ct.CDLL(str(Path(__file__).with_name("short_joins.so")))
pointer = ct.POINTER(ct.c_int)
lib.joins.argtypes = [ct.c_int, ct.c_char_p, ct.c_int, pointer, ct.c_int, ct.c_int, ct.c_int, pointer]
lib.joins.restype = ct.c_int


def replay(search, words, ids, pos, out):
    data = iter(out)

    def word():
        n = next(data)
        assert n > 0
        return tuple(next(data) for _ in range(n))

    for target in data:
        assert 1 <= target < len(words) and target not in pos
        proof = []
        have = {words[i]: i for i in pos}
        premises = set()
        for _ in range(next(data)):
            x, y = word(), word()
            for t in [x, y]:
                index = have[canonical(t)]
                if index:
                    premises.add(ids[index])
            have[canonical(y + inverse(x))] = 0
            proof.append(["join", x, y])
        assert premises and words[target] in have and proof
        search.add(ids[target], *(-i for i in sorted(premises)))
        search.witnesses[len(search.cnf)] = proof


class JoinSearch:
    def __init__(self):
        self.data = None

    def __call__(self, search):
        if self.data is None:
            self.words, self.ids = zip(*search.base)
            self.data = encoded(self.words)
            self.n = len(self.words)
            self.output = (ct.c_int * 16000)()
        model = set(search.solver.get_model())
        pos = [i for i, t in enumerate(self.ids) if i and t in model]
        positive = (ct.c_int * len(pos))(*pos)
        for width, steps in ((9, 50), (12, 90), (16, 125), (20, 190)):
            while True:
                n = lib.joins(self.n, self.data, len(pos), positive,
                              steps, width, len(self.output), self.output)
                assert n >= 0
                if n <= len(self.output):
                    break
                self.output = (ct.c_int * n)()
            if n:
                replay(search, self.words, self.ids, pos, self.output[:n])
                return
        add_witness(search)
