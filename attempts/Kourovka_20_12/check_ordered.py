"""Bounded parity check for the experimental ordered overlap search.

Compile ordered_joins.cpp as ordered_joins.so and build the two native
libraries in replay-twelve.sh. Only table 193 is tested. No new table
is certified by this test.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import ctypes as ct
import os
from pathlib import Path

from active_tables import parse, path
from contact_search import dimacs
from join_search import encoded, pointer, replay
from relation_chain import add_witness
from table_checks import inspect_table
from table_clauses import TableSearch, simplify
from word_oracle import fast_refine

HERE = Path(__file__).resolve().parent
lib = ct.CDLL(str(HERE / "ordered_joins.so"))
lib.ordered.argtypes = [ct.c_int, ct.c_char_p, ct.c_int, pointer, ct.c_int, pointer]
lib.ordered.restype = ct.c_int


class OrderedSearch:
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
        while True:
            n = lib.ordered(self.n, self.data, len(pos), positive, len(self.output), self.output)
            assert n >= 0
            if n <= len(self.output):
                break
            self.output = (ct.c_int * n)()
        if n:
            replay(search, self.words, self.ids, pos, self.output[:n])
        else:
            add_witness(search)


def check():
    assert os.environ.get("PYTHONHASHSEED") == "0"
    size, index = (3, 5, 4), 193
    record = next(line.split() for line in (HERE / "trace-354-partial.log").read_text().splitlines()
                  if line.startswith("354 193 "))
    pair = parse(path(size).read_text().splitlines()[index])
    inputs, steps = simplify(size, pair)
    search = TableSearch()
    try:
        search.add_table(size, pair, inputs)
        assert search.solver.solve()
        rounds = fast_refine(search, OrderedSearch(), 5000)
        assert search.solver.get_status() is False
        file = HERE / ".work" / "probe193.cnf"
        file.parent.mkdir(exist_ok=True)
        dimacs(file, search.pool.top, search.cnf)
        n, m, count, digest = inspect_table(size, index, steps, search.witnesses, file)
        assert (n, m, rounds) == tuple(int(record[i]) for i in (5, 6, 11))
        assert count["derivation"] == len(search.witnesses) == rounds
        assert digest == record[-1]
        print("PASS table", index, "clauses", m, "derivations", rounds, "sha256", digest)
    finally:
        search.solver.delete()


if __name__ == "__main__":
    check()
