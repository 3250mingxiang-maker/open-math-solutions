"""Generate kernel-checkable bounds for the three horizontal families of case 85.

The finite certificate uses positive disjunctions of pairs of contacts.
A conflict uses two differences or a triangle and one difference. All
masks, rotations, root identities and coverage references are checked
in the Lean kernel.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import heapq
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from parallel_certificate import expressions, fields, header, mask_of, pack, turns
from square_certificate import atomic, inv, prove_collision
from square_certificate import reduce_word as red

MIDDLE = ("", "x", "y")
DOUBLE = ("", "Yx")
SINGLE = ("",)
LABELS = ("first", "second", "third")


def times(L, R):
    return {red(a + b) for a, b in product(L, R)}


def quot(L, R):
    return {red(inv(b) + a) for a, b in product(L, R)}


def horizontal(block):
    first = times(MIDDLE, DOUBLE)
    second = times(MIDDLE, block)
    words = set()
    for other in ("X", "Y"):
        words |= quot(times(("", other), first), times(("", other), second))
    return sorted(words - quot(first, second))


def hook(title, sources):
    return (
        header(title)
        .replace("parallel_certificate.py", "triangle_certificate.py")
        .replace("public import maskwords", "\n".join("public import " + s for s in sources))
    )


def vector(items, size):
    return (
        "["
        + ",\n   ".join(",".join(map(str, items[k : k + size])) for k in range(0, len(items), size))
        + "]"
    )


def bins(ids, words, name):
    def test(s):
        return prove_collision([words[i] for i in s])

    denied = []
    bins = []
    for i in ids:
        bad = [j for j in ids if j < i and test([i, j]) is not None]
        denied.extend((i, j) for j in bad)
        bins.append("⟨" + str(i) + ",1," + vector(bad, 36) + "⟩")
    stop = set(denied)

    def permitted(s):
        return not any((j, i) in stop for i, j in combinations(s, 2))

    pairs = [s for s in combinations(ids, 2) if permitted(s)]
    triples = [s[::-1] for s in combinations(ids, 3) if permitted(s)]
    print(
        name,
        "words",
        len(ids),
        "denied pairs",
        len(denied),
        "possible pairs",
        len(pairs),
        "denied triples",
        len(triples),
    )
    res = f"\ndef {name}Bins : List Bin :=\n  " + vector(bins, 1) + "\n"
    for suffix, cases in [("Pairs", denied), ("Triples", triples)]:
        codes = [test(q) for q in cases]
        assert None not in codes
        res += f"\ndef {name}{suffix} : List ℕ :=\n  " + vector(codes, 10) + "\n"
    return pairs, res


def families():
    a = horizontal(DOUBLE)
    b = horizontal(SINGLE)
    assert (len(a), len(b)) == (36, 24)
    words = a + b + b
    groups = [range(36), range(36, 60), range(60, 84)]
    body = hook("Horizontal comparison words and forbidden subsets", ["bin_options", "thin_need"])
    body += "\ndef triWords : List Alphabet :=\n  " + expressions(words) + "\n"
    body += """
def triWord (i : ℕ) : Alphabet := triWords[i]?.getD 1
def triTag (i : ℕ) := if i < 36 then 0 else if i < 60 then 1 else 2
"""
    candidates = []
    for k, ids in enumerate(groups):
        c, s = bins(ids, words, LABELS[k])
        candidates.append(c)
        body += s
    assert list(map(len, candidates)) == [176, 36, 36]
    body += """
def triChoices (i : ℕ) : List ℕ :=
  if i = 0 then binOptions firstBins else
  if i = 1 then binOptions secondBins else binOptions thirdBins

end Kourovka.«20.12»
"""
    return words, candidates, body


def encodings(words):
    def variants(start, word, index_bits, shift_bits):
        out = {}
        for z, shift in turns(word):
            assert shift < 2**shift_bits
            for n in range(1, min(16, len(z)) + 1):
                t = z[: len(z) // n]
                if t * n == z:
                    y = start + ((shift + ((n - 1) << shift_bits)) << index_bits)
                    out[t] = min(out.get(t, y), y)
        return out

    @lru_cache(None)
    def difference(p):
        i, j = p
        return variants(i + 256 * j, red(words[i] + inv(words[j])), 16, 5)

    @lru_cache(None)
    def twice(p, q):
        for a, i in difference(p).items():
            for b, j in difference(q).items():
                c = atomic(red(a + b))
                if c is not None:
                    return i + (j << 25) + (c << 50)
        return None

    def tri_args(t):
        i, j, k = t
        assert i < 36 <= j < 60 <= k < 84
        return i + 128 * j + 16384 * k, red(words[j] + inv(words[i]) + inv(words[k]))

    @lru_cache(None)
    def triangle(t):
        v, y = tri_args(t)
        k = atomic(y)
        if k is not None:
            return v + (257 * t[0] << 31) + (k << 56)
        return None

    def joint(t, q):
        v, y = tri_args(t)
        for a, i in variants(v, y, 21, 6).items():
            for b, j in difference(q).items():
                c = atomic(red(a + b))
                if c is not None:
                    return i + (j << 31) + (c << 56)
        return None

    return twice, triangle, joint


def prefer_triangle_rows(options):
    """Choose a deterministic cover, reusing simple triangle conflicts."""
    by_test = defaultdict(set)
    for i, ts in enumerate(options):
        for t in ts:
            by_test[t].add(i)
    rank = [(-len(hits), t) for t, hits in by_test.items()]
    heapq.heapify(rank)
    answer = {}
    while rank:
        neg, t = heapq.heappop(rank)
        hits = by_test[t]
        if not hits:
            continue
        if -neg != len(hits):
            heapq.heappush(rank, (-len(hits), t))
            continue
        for i in sorted(hits):
            assert i not in answer
            answer[i] = mask_of(t)
            for r in options[i]:
                by_test[r].remove(i)
    return answer


def proof(words, goals):
    twice, triangle, joint = encodings(words)
    first, second, third = goals
    terms = {}
    triangles = {}
    nodes = {}
    candidates = []
    references = []
    work = {}
    active = 0
    rare = 0
    extra = 0
    for b, c in product(second, third):
        p = mask_of(b + c)
        direct = twice(b, c)
        if direct is not None:
            terms[p] = direct
            continue
        active += 1
        step = []
        for a in first:
            table = list(product(a, b, c))
            opts = [t for t in table if triangle(t) is not None]
            if opts:
                references.append((step, len(step)))
                candidates.append(opts)
                step.append(None)
                continue
            rare += 1
            for q in (b, c):
                code = twice(a, q)
                if code is not None:
                    m = mask_of(a + q)
                    terms[m] = code
                    step.append(m)
                    break
            else:
                extra += 1
                for t, q in product(table, (a, b, c)):
                    code = joint(t, q)
                    if code is not None:
                        m = mask_of(t + q)
                        triangles[m] = code
                        step.append(m)
                        break
                else:
                    raise ValueError((a, b, c))
        work[p] = step
    chosen = prefer_triangle_rows(candidates)
    for i, (step, j) in enumerate(references):
        m = chosen[i]
        step[j] = m
        if m not in triangles:
            t = next(t for t in candidates[i] if mask_of(t) == m)
            triangles[m] = triangle(t)
            assert triangles[m] is not None
    assert (active, rare, extra) == (267, 44, 4), (active, rare, extra)
    print(
        "compatible second and third",
        active,
        "pairings with no direct triangle rejection",
        rare,
        "requiring a joint triangle test",
        extra,
    )
    for p, step in work.items():
        nodes[p] = (0, step)
    for b in second:
        nodes[mask_of(b)] = (2, [mask_of(b + c) for c in third])
    nodes[0] = (1, [mask_of(b) for b in second])
    keys = [*terms, *triangles, *nodes]
    ids = {m: i for i, m in enumerate(keys)}
    assert len(ids) == len(keys) < 32768
    refs = []
    for m, (goal, arcs) in nodes.items():
        assert len(arcs) == len(goals[goal])
        for s, t in zip(arcs, goals[goal], strict=True):
            assert ids[s] < ids[m] and not (s & ~(m | mask_of(t)))
        refs.append(goal + 32 * fields([ids[s] for s in arcs], 15))
    print(
        "term tests",
        len(terms),
        "triangle tests",
        len(triangles),
        "deductions",
        len(nodes),
        "references",
        sum(len(a) for g, a in nodes.values()),
    )
    return keys, list(terms.values()), list(triangles.values()), refs


def proof_file(keys, terms, tris, refs):
    body = hook("The contact triangle certificate", ["triangle_limits", "triangle_check"])
    body += "\ndef triMasks : Pages :=\n  " + pack(keys, 84, 32) + "\n"
    body += "\ndef triDifferences : Pages :=\n  " + pack(terms, 83, 32) + "\n"
    body += "\ndef triTests : Pages :=\n  " + pack(tris, 89, 32) + "\n"
    body += "\ndef triDeductions : Pages :=\n  " + pack(refs, 2645, 1) + "\n"
    body += f"""
def triDB (i : ℕ) : ℕ := triMasks.field 84 32 i
def triDiffCode (i : ℕ) : ℕ := triDifferences.field 83 32 i
def triTestCode (i : ℕ) : ℕ := triTests.field 89 32 (i-{len(terms)})
def triRefCode (i : ℕ) : ℕ := triDeductions.field 2645 1 (i-{len(terms) + len(tris)})

def triDiffOk (i : ℕ) : Bool := termTest triWord triTag (triDB i) (triDiffCode i)
def triTestOk (i : ℕ) : Bool := triTest triWord triTag (triDB i) (triTestCode i)
def triStepOk := optionLine triDB triChoices triRefCode

end Kourovka.«20.12»
"""
    return body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate both Lean data files")
    args = parser.parse_args()
    words, candidates, bin_source = families()
    data = proof_file(*proof(words, candidates))
    for path, s in [(Path("triangle_bins.lean"), bin_source), (Path("triangle_data.lean"), data)]:
        if args.write:
            path.write_text(s, encoding="utf-8")
        assert path.read_text(encoding="utf-8") == s, path
        print("PASS", path, len(s.encode("utf-8")), "bytes")


if __name__ == "__main__":
    main()
