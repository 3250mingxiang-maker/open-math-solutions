"""Generate rotation witnesses for the two square-case comparison bounds.

Only the generated data are used in Lean. The proof of soundness is
parametric in all words, masks, budgets and certificate integers.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import argparse


def inv(s):
    return s[::-1].swapcase()


def reduce_word(s):
    stack = []
    for a in s:
        if stack and stack[-1] == a.swapcase():
            stack.pop()
        else:
            stack.append(a)
    return "".join(stack)


def cyclic(s):
    n = 0
    while 2 * n < len(s) and s[n].swapcase() == s[-1 - n]:
        n += 1
    return s[n : len(s) - n], n


def shifts(s):
    t, n = cyclic(s)
    for i in range(len(t)):
        yield t[i:] + t[:i], n + i


def atomic_words(bases=(("x", "y"), ("y", "x"), ("Xy", "y"))):
    # The checker uses bases (x,y), (y,x), (x^{-1}y,y), allowing
    # inversion of the second generator. The other fields record the
    # shape, two exponents, and a possible positive power.
    data = {}
    for m, n in product(range(16), repeat=2):
        for basis, (a, b0) in enumerate(bases):
            for flip, b in enumerate((b0, inv(b0))):
                patterns = [
                    a * (m + 1) + b * n,
                    a * (m + 1) + b + inv(a) * (n + 1) + inv(b),
                    a * (m + 1) + b + a * (n + 1) + inv(b),
                    a * (m + 1) + b + inv(a) * n + b,
                    a * (m + 1 + n) + b + a * n + b,
                ]
                for shape, r in enumerate(patterns):
                    y, off = cyclic(reduce_word(r))
                    assert y and off < 64
                    for e in range(1, min(24 // len(y), 20) + 1):
                        key = basis + 3 * flip + 6 * shape + 30 * m + 960 * n + 30720 * (e - 1)
                        base = 8192 * key + 128 * off
                        for i in range(len(y)):
                            z = (y[i:] + y[:i]) * e
                            # For a rotation of a forbidden word, a rotation
                            # of the tested word returns it to the base.
                            for f, t in enumerate((z, inv(z))):
                                k = i if f else (-i) % len(y)
                                code = base + 2 * k + f
                                data[t] = min(data.get(t, code), code)
    return data


ATOMS = atomic_words()


def atomic(t):
    z, n = cyclic(t)
    if z not in ATOMS:
        return None
    code = ATOMS[z]
    assert code % 128 + 2 * n < 128
    return code + 2 * n


def prove_collision(q):
    """q is a proposed fiber. Derive a word that cannot be trivial."""
    if len(q) == 2:
        return atomic(reduce_word(q[0] + inv(q[1])))
    basic = {}
    for i, j in permutations(range(len(q)), 2):
        assert i < 4 and j < 4
        for u, k in shifts(reduce_word(q[i] + inv(q[j]))):
            assert k < 64
            basic.setdefault(u, i + 4 * j + 16 * k)
    two = {}
    for u, v in combinations(basic, 2):
        t = reduce_word(u + v)
        if not t:
            continue
        code = basic[u] + 1024 * basic[v]
        hit = atomic(t)
        if hit is not None:
            return hit + 8589934592 * (1 + code)
        if len(cyclic(t)[0]) <= 12:
            for a, i in shifts(t):
                for f, z in enumerate((a, inv(a))):
                    two.setdefault(z, (code, 2 * i + f))
    for z, (code, k) in two.items():
        assert k < 128
        for u, d in basic.items():
            hit = atomic(reduce_word(z + u))
            if hit is not None:
                return hit + 8589934592 * (1 + code + 1048576 * (1 + k + 128 * d))
    raise ValueError(f"Uncertified fiber {q}")


def square_tables():
    p = {"", "X", "XyXy", "XyX"}
    b = {"", "x", "y"}
    d = {"", "Yx"}
    r = {reduce_word(a + t) for a, t in product(p, b)}
    counts = Counter(reduce_word(a + t + z) for a, t, z in product(p, b, d))
    q = set(counts)
    ones = [k for k, n in counts.items() if n == 1]
    assert (len(r), len(q), len(ones)) == (9, 14, 8)

    def cost(s, forbidden):
        return Counter(
            t for a, c in product(s, ones) if (t := reduce_word(inv(a) + c)) not in forbidden
        )

    pair = cost(q, {"", "Xy", "Yx"})
    point = cost(r, {"", "Yx"})
    # Order the words of pair-weight one by the two possible leading
    # powers of Xy for each fixed tail. Each group has size 18.
    colors = {"X": 0, "XyX": 0, "XYx": 1, "XyXYx": 1, "xYx": 2, "XyXyxYx": 2, "y": 3, "XyXyy": 3}

    def key(t):
        if pair[t] != 1:
            return (-pair[t], -point[t], t)
        (a,) = [a for a in ones if reduce_word(a + inv(t)) in q]
        return (-1, colors[a], t)

    words = sorted(set(pair) | set(point), key=key)
    return words, pair, point, sorted(q)


def risky(tail, budget, chosen=()):
    if not tail:
        return
    (idx, weight, avoid), *rest = tail
    if not any(j in avoid for j in chosen):
        new = (idx,) + chosen
        if weight > budget:
            yield new
        else:
            yield from risky(rest, budget - weight, new)
    yield from risky(rest, budget, chosen)


def make_data():
    words, pair, point, labels = square_tables()
    rows = []
    paircodes = []
    for i, x in enumerate(words):
        mask = []
        for j, y in enumerate(words[:i]):
            v = prove_collision([x, y])
            if v is not None:
                mask.append(j)
                paircodes.append(v)
        rows.append((i, pair[x], point[x], mask))
    print(len(words), "words,", len(paircodes), "direct conflicts")
    allcodes = []
    for col, budget in [(1, 4), (2, 3)]:
        view = [(r[0], r[col], r[3]) for r in rows if r[col]]
        excess = list(risky(view, budget))
        proofs = [prove_collision([words[j] for j in q]) for q in excess]
        assert all(p is not None for p in proofs)
        print(
            "budget",
            budget,
            "excess",
            len(proofs),
            "three-step",
            sum(p // 8589934592 > 1048576 for p in proofs),
        )
        allcodes.append(proofs)
    faith = [prove_collision([a, b]) for i, a in enumerate(labels) for b in labels[:i]]
    assert all(x is not None for x in faith)
    return words, rows, paircodes, *allcodes, labels, faith


def word_term(w):
    return "*".join({"x": "wx", "X": "wx⁻¹", "y": "wy", "Y": "wy⁻¹"}[a] for a in w) or "1"


def literal(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def lines(xs, width):
    return (
        "["
        + ",\n   ".join(",".join(map(str, xs[i : i + width])) for i in range(0, len(xs), width))
        + "]"
    )


def source():
    words, rows, pairs, big, small, labels, faith = make_data()
    slots = ["⟨" + ",".join([str(i), str(p), str(s), literal(a)]) + "⟩" for i, p, s, a in rows]
    return (
        """/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pairview

/-!
# Kourovka 20.12. Comparison witnesses for the square case

Generated by square_certificate.py. The checking lemmas do not rely on
the generator. All entries are checked in Lean, including the two
multiset identities that relate the table to the specified products.
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

def squareLabels : List Alphabet :=
  """
        + lines([word_term(w) for w in labels], 3)
        + """

def squareSeparators : List ℕ :=
  """
        + lines(faith, 9)
        + """

def squareCatalog : List Alphabet :=
  """
        + lines([word_term(w) for w in words], 3)
        + """

def squareKey (i : ℕ) : Alphabet := squareCatalog[i]?.getD 1

def squareBins : List DualBin :=
  """
        + lines(slots, 1)
        + """

set_option maxRecDepth 20000 in
def squareConflicts : List ℕ :=
  """
        + lines(pairs, 9)
        + """

def squarePairChecks : List ℕ :=
  """
        + lines(big, 4)
        + """

def squarePointChecks : List ℕ :=
  """
        + lines(small, 4)
        + """

end Kourovka.«20.12»
"""
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the Lean data file")
    args = parser.parse_args()
    data = source()
    dest = Path(__file__).with_name("squaredata.lean")
    if args.write:
        dest.write_text(data)
    assert dest.read_text() == data
    print("PASS", dest.name, "matches regenerated data")
