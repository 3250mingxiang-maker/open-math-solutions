"""Witnesses for the auxiliary obstructions in the parallel exclusion."""

if not __debug__:
    raise RuntimeError("assertions required")
import argparse
from collections import Counter, deque
from functools import lru_cache
from itertools import product
from pathlib import Path

from horn_algebra import fixed
from horn_pages import fields, finish, header, segs
from horn_problem import BB, W, canon
from overlap_certificate import proof as axis_proof
from square_certificate import cyclic, inv, reduce_word


def ev(w, a, b):
    return reduce_word(w.translate({ord("x"): a, ord("X"): inv(a), ord("y"): b, ord("Y"): inv(b)}))


def shift_code(w, target):
    s, j = cyclic(reduce_word(w))
    for k in range(len(s)):
        p = s[k:] + s[:k]
        if p == target:
            return 2 * (k + j)
        if inv(p) == target:
            return 2 * (k + j) + 1
    raise ValueError((w, target))


def signed_pairs():
    for a in "xXyY":
        for b in "xXyY":
            if b.lower() != a.lower():
                mapping = {ord(a): "x", ord(inv(a)): "X", ord(b): "y", ord(inv(b)): "Y"}
                yield a, b, "x".translate(mapping), "y".translate(mapping)


def bs(a, b, k):
    if not k:
        return a
    return inv(b) + a + b + (inv(a) * k if k > 0 else a * (-k))


def normal_moves():
    for i in (0, 1):
        a, b = "xy"[i], "yx"[i]
        for c in [b, inv(b)]:
            for left in (False, True):
                new = c + a if left else a + c
                old = inv(c) + a if left else a + inv(c)
                yield (new, b, old, b) if not i else (b, new, b, old)


def simple(r):
    for a, b, x, y in signed_pairs():
        if r.count(a.lower()) + r.count(a.upper()) == 1 and a in r:
            before, after = r.split(a)
            s = after + before
            rem = ev(s, x, y)
            yield a + s, b, ev(x, "x" + inv(rem), "y"), ev(y, "x" + inv(rem), "y"), 0
        n = len(r) - 3
        if n > 0:
            for k in [n, -n]:
                if canon(bs(a, b, k)) == r:
                    yield a, b, x, y, k


@lru_cache(None)
def frame(w):
    """Find a new pair, its inverse change of coordinates, and an ascending relation."""
    r = canon(w)
    todo = deque([(r, "x", "y", "x", "y")])
    seen = {r}
    while todo:
        t, s, u, p, q = todo.popleft()
        for a, b, x, y, k in simple(t):
            g, h = ev(a, s, u), ev(b, s, u)
            i, j = ev(p, x, y), ev(q, x, y)
            assert ev(i, g, h) == "x" and ev(j, g, h) == "y"
            assert canon(bs(g, h, k)) == r
            return g, h, i, j, k
        for a, b, x, y in normal_moves():
            v = canon(ev(t, a, b))
            if len(v) > len(t) or v in seen:
                continue
            seen.add(v)
            todo.append((v, ev(x, s, u), ev(y, s, u), ev(p, a, b), ev(q, a, b)))
    raise ValueError(w)


def pair(w, s):
    a, b = ["yu", "xu", "xy"][s]
    trans = {ord(a): "x", ord(a.upper()): "X", ord(b): "y", ord(b.upper()): "Y"}
    x, y, i, j, m = frame(w.translate(trans))
    code = shift_code(ev(bs(x, y, m), a, b), w)
    return x, y, i, j, m, code


def global_rule(w):
    if "u" not in w.lower():
        code = axis_proof(w, "")
        assert code is not None
        return "axis", code
    for i, j in product(range(len(W)), repeat=2):
        t = "u" + W[j] + inv(W[i])
        if canon(t) == w:
            return "disjoint", (i, j, shift_code(t, w))
    for c in [w, inv(w)]:
        for j in range(len(c)):
            a = c[j:] + c[:j]
            for k in range(1, len(c) + 1, 2):
                if a[:k].lower() != "ux" * (k // 2) + "u":
                    break
                if a[k:] in BB:
                    return "path", (a[:k], a[k:], shift_code(a, w))
    raise ValueError(w)


def read_stops(d):
    ans = []
    with (d / "stops.txt").open() as f:
        for line in f:
            i, s, r = line.split()
            assert int(i) == len(ans) and canon(r) == r
            ans.append((int(s), r))
    return ans


def two_bits(w):
    assert len(w) < 16
    return len(w) + 16 * fields(["xXyY".index(c) for c in w], 2)


def quotient_code(i, j):
    assert 0 <= i < 5 and 0 <= j < 5
    return 2 * j + 16 * i


def witness(s, w):
    if s == 3:
        rule, t = global_rule(w)
        if rule == "axis":
            return rule, 2 * t
        if rule == "disjoint":
            i, j, k = t
            z = quotient_code(i, j)
        else:
            a, b, k = t
            assert len(a) % 2 == 1 and len(a) < 32
            flip = int(b not in W)
            i = W.index(b if not flip else inv(b))
            signs = fields([int(c.isupper()) for c in reversed(a)], 1)
            z = 1 + 2 * (len(a) // 2) + 32 * flip + 64 * i + 512 * signs
        assert k < 128
        return rule, 1 + 2 * (k + 128 * z)
    a, b, x, y, m, c = pair(w, s)
    assert abs(m) < 32
    p = fields([two_bits(r) for r in (a, b, x, y)], 32)
    return "frame", p + ((abs(m) + 32 * (m < 0) + 64 * c) << 128)


def generate(z, d, path):
    path.mkdir(exist_ok=True, parents=True)
    data = read_stops(d)
    checks = [witness(s, w) for s, w in data]
    print(z, "exclusions", len(checks), dict(Counter(r for r, _ in checks)))
    key = f"horn{z}"
    name = f"{key}_stops"
    b = f"{key}Book"
    body = header([f"{key}_book", "horn_stops"], f"Excluded words in case {z}") + "\n"
    body += fixed(f"{key}Blockers", [t for _, t in checks], 144, 128)
    body += f"""
noncomputable def {key}BlockTest : ℕ → Bool := {b}.stopLine {key}Blockers
"""
    parts = [(i, min(24, len(checks) - i)) for i in range(0, len(checks), 24)]
    body += segs(f"{key}Checked", f"{key}BlockTest", parts)
    body += f"""
theorem {key}Valid {{G : Type*}} [Group G] [DecidableEq G] {{f : Alphabet →* G}}
    {{C : Finset G}} (h : ParallelData f C) : {b}.valid f :=
  WordBook.stop_sound (V := {key}Blockers) h {key}Checked
"""
    finish(path / (name + ".lean"), body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(71, 72))
    parser.add_argument("dest", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.case, args.dest, args.out)
