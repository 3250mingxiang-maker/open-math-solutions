"""Independent exhaustive check of the four block bounds in case 85.

This checker derives all horizontal comparisons from the suffix sets. It
reads only the catalogs in the generated Lean data. It recomputes all
incompatibilities, without reading the bin graph, selectors or proofs.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import re
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

A, B = "a", "b"
I, J = "A", "B"
D = J + A
E = ""
RINGS = ("aA", "Aa", "bB", "Bb")


def reduce_path(path):
    while True:
        old = path
        for pair in RINGS:
            path = path.replace(pair, "")
        if path == old:
            return path


def undo(path):
    return path[::-1].swapcase()


def core(path):
    t = reduce_path(path)
    while t and t[0] == t[-1].swapcase():
        t = t[1:-1]
    return t[: (t + t).find(t, 1)] if t else t


def turns(path):
    a = core(path)
    return frozenset(s[j:] + s[:j] for s in [a, undo(a)] for j in range(len(a)))


def brief(path):
    return min(turns(path), default="")


@lru_cache(40000)
def excluded(path):
    # Root extraction is valid in a torsion-free group. In coordinates
    # (a,b), (b,a), (a^-1 b,b) test the number of occurrences of the
    # second letter and the number of cyclic runs.
    for change in [{}, {"a": "b", "b": "a", "A": "B", "B": "A"}, {"a": "bA", "A": "aB"}]:
        t = core(path.translate(str.maketrans(change)))
        if t and (t.lower().count("b") <= 2 or sum(t[j] != t[j - 1] for j in range(len(t))) <= 2):
            return True
    return False


def refute(chosen, extra=""):
    # Relations from the entire fiber plus an optional equality to 1.
    base = {brief(r + undo(s)) for r, s in combinations(chosen, 2)}
    if extra:
        base.add(brief(extra))
    assert "" not in base
    if any(excluded(t) for t in base):
        return 1
    steps = set().union(*(turns(t) for t in base))
    pool = set()
    for t in steps:
        for u in steps:
            a = core(t + u)
            if excluded(a):
                return 2
            if 0 < len(a) <= 12:
                pool.add(brief(a))
    for t in pool:
        for r in turns(t):
            for u in steps:
                if excluded(r + u):
                    return 3
    raise ValueError(("unresolved", chosen, extra))


def entries(s):
    return {reduce_path(z + c) for z in (E, A, B) for c in s}


def read(text, key, kind):
    part = text.split("def " + key + " : " + kind + " :=\n", 1)[1].split("\n\n", 1)[0].strip()

    def single(t):
        r = {"wx": "a", "wy": "b", "wx⁻¹": "A", "wy⁻¹": "B", "1": ""}
        return reduce_path("".join(r[k] for k in t.strip().split("*")))

    if kind == "Alphabet":
        return single(part)
    assert part.startswith("[") and part.endswith("]")
    return [single(v) for v in part[1:-1].split(",")]


def compare(text, key, blocks):
    x, y = map(entries, blocks)
    assert len(x) + len(y) == 12
    ban = {reduce_path(undo(q) + p) for q in y for p in x}
    terms = {}
    lost = []
    for i, direction in enumerate([I, J]):

        def chart(source, is_last, direction=direction):
            costs = {}
            for t in source:
                color = 0
                if key == "tinted":
                    if is_last and t == A:
                        continue
                    color = int(t in ((E, D) if is_last else (I, A, B, A + D)))
                for j, l in enumerate((E, direction)):
                    w = reduce_path(l + t)
                    code = color ^ j if key == "tinted" else 0
                    assert costs.setdefault(w, code) == code
            return costs

        row0 = chart(x, False)
        row1 = chart(y, True)
        assert len(row0) + len(row1) == (18 if key == "tinted" else 19)
        for row in (row0, row1):
            for v, w in combinations(sorted(row), 2):
                t = brief(v + undo(w))
                if not excluded(t):
                    assert row[v] == row[w]
                    lost.append((i, t))
        for p, cp in row0.items():
            for q, cq in row1.items():
                if cp != cq:
                    continue
                word = reduce_path(undo(q) + p)
                if word not in ban:
                    assert word not in terms
                    terms[word] = i
    labels = read(text, key + "Terms", "List Alphabet")
    assert len(labels) == len(terms) and set(labels) == set(terms)
    if key == "fFour":
        recorded = [brief(read(text, "joinRel" + str(i), "Alphabet")) for i in range(3)]
        assert Counter(lost) == Counter([(0, recorded[0]), (1, recorded[1]), (1, recorded[2])])
        for r, s in combinations(recorded, 2):
            refute([E, r, s])
    else:
        assert not lost
    return terms, lost


def audit(key, terms, extras):
    support = sorted(terms)
    denied = {frozenset((p, q)) for p, q in combinations(support, 2) if excluded(p + undo(q))}
    checks = Counter()
    # Enumerate subsets directly. Any four surviving horizontal contacts
    # are impossible. The colored test also checks all overweight triples.
    for n in (3, 4):
        if n == 3 and not extras and key != "tinted":
            continue
        for pick in combinations(support, n):
            if any(frozenset(pair) in denied for pair in combinations(pick, 2)):
                continue
            if n == 4:
                checks[("four", refute(pick))] += 1
                continue
            if key == "tinted" and sum(terms[e] == 0 for e in pick) >= 2:
                checks[("colored", refute(pick))] += 1
            for position, rule in extras:
                if sum(terms[e] != position for e in pick) >= 2:
                    checks[("conditional", refute(pick, rule))] += 1
    print(
        key,
        len(terms),
        "comparisons",
        len(denied),
        "immediate pair exclusions",
        len(extras),
        "possible local equalities",
        sorted(checks.items()),
    )


def main():
    text = Path(__file__).with_name("block_tables.lean").read_text(encoding="utf-8")
    pair = [E, D]
    for key, p, q in [
        ("dThree", [D * j for j in range(3)], pair),
        ("dFour", [D * j for j in range(4)], [E]),
        ("fThree", pair + [I], pair),
        ("fFour", pair + [I, undo(D) + I], [E]),
        ("tinted", pair + [I], pair),
    ]:
        terms, exceptions = compare(text, key, (p, q))
        audit(key, terms, exceptions)
        short, n = re.subn(r"(def " + key + r"Terms : List Alphabet :=\s*\[)[^,]+,", r"\g<1>", text)
        assert n == 1
        changes = [short]
        if key == "fFour":
            fake, n = re.subn(r"(def joinRel0 : Alphabet :=\s*)\S+", r"\g<1>1", text)
            assert n == 1
            changes.append(fake)
        for bad in changes:
            try:
                compare(bad, key, (p, q))
            except AssertionError:
                continue
            raise RuntimeError("damaged input accepted")
    print("Rejected a missing comparison in each catalog and a substituted local relator")
    print("PASS all five catalogs and bounds without bin or certificate data")


if __name__ == "__main__":
    main()
