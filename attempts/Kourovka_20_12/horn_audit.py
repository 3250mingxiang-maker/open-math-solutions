"""Independent reader for the parallel-grid Lean tables.

Reconstruct the page trees from the source, check the group calculations
with signed integer lists, then compare the clause and propagation pages
with DIMACS and positive LRAT and re-evaluate every propagation. This
reader imports no other submission code. Run after horn_replay.py.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import re
from collections import Counter
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent


def fails(func, *args):
    try:
        func(*args)
    except (AssertionError, ValueError, IndexError, KeyError, StopIteration):
        return
    raise AssertionError("mutated data accepted")


def check_files(root):
    records = (HERE / "horn-hashes.txt").read_text().splitlines()
    assert len(records) == 103
    seen = set()
    for line in records:
        digest, name = line.split()
        assert name not in seen
        seen.add(name)
        assert sha256((root / name).read_bytes()).hexdigest() == digest, name
    assert len([s for s in seen if s.endswith(".lean")]) == 87


class Parsed:
    """A join consults the low bit first. Interleave the children to unroll it."""

    def __init__(self, path):
        self.src = path.read_text()
        tables = self.tables = {}
        token = re.compile(r"\s*(\(\.join|\(\.data 0x[0-9a-f]+\)|[A-Za-z][A-Za-z0-9]*|\))")
        for match in re.finditer(r"^noncomputable def (\w+) : Pages :=\s*", self.src, re.MULTILINE):
            name = match.group(1)
            p = match.end()

            def read():
                nonlocal p
                m = token.match(self.src, p)
                assert m is not None
                x = m.group(1)
                p = m.end()
                if x.startswith("(.data"):
                    return [int(x[7:-1], 16)]
                if x == "(.join":
                    left = read()
                    right = read()
                    assert self.src[p] == ")" and len(left) - len(right) in (0, 1)
                    p += 1
                    a = [0] * (len(left) + len(right))
                    a[::2], a[1::2] = left, right
                    return a
                return tables[x]

            assert name not in tables
            tables[name] = read()
            assert self.src[p] == "\n"

    def get(self, name, width, stride):
        arr = self.tables[name]
        mask = (1 << width) - 1

        def val(i):
            assert i >= 0
            page, offset = divmod(i, stride)
            return (arr[page] >> (width * offset)) & mask

        return val

    def fixed(self, name, width, stride):
        pattern = rf"\b{name}Page.readNat {stride} {width} {(1 << width) - 1} i\b"
        assert re.search(pattern, self.src), name
        return self.get(name + "Page", width, stride)

    def var(self, name, width, stride):
        arr = self.tables[name]

        def field(ptr):
            size = ptr >> 26
            j, n = divmod(ptr % (1 << 26), stride)
            return (arr[j] >> (width * n)) & ((1 << (width * size)) - 1)

        return field

    def interval(self, prefix):
        leaves = [
            tuple(map(int, r))
            for r in re.findall(
                rf"^theorem {prefix}Check_(\d+) : segment {prefix}Test (\d+) (\d+) = true := by\n  decide \+kernel$",
                self.src,
                re.MULTILINE,
            )
        ]
        m = re.search(
            rf"^theorem {prefix}Check : segment {prefix}Test (\d+) (\d+) = true", self.src, re.MULTILINE
        )
        first, size = map(int, m.groups())
        consecutive(leaves, first, size)
        return first, size


def consecutive(leaves, first, total):
    start = first
    for k, (idx, at, n) in enumerate(leaves):
        assert idx == k and n > 0 and at == start
        start += n
    assert start == first + total


def to_letters(s):
    return tuple(("xyuvw".index(c.lower()) + 1) * (-1 if c.isupper() else 1) for c in s)


def decode(v):
    n = v % 64
    v >>= 6
    word = []
    for _ in range(n):
        c = v % 16
        assert c < 10
        word.append((c // 2 + 1) * (-1 if c % 2 else 1))
        v >>= 4
    assert not v
    return tuple(word)


def rev(w):
    return tuple(-a for a in w[::-1])


def simplify(w):
    # Delete adjacent inverse pairs, without any cyclic or power rule.
    out = []
    for t in w:
        if out and out[-1] == -t:
            out.pop()
        else:
            out.append(t)
    return tuple(out)


def conj(w, shift):
    # Truncating the prefix is the same convention as List.take.
    t = simplify(w)
    return simplify(t[shift:] + t[:shift])


def orient(w, code):
    t = conj(w, code // 2)
    return rev(t) if code % 2 else t


def tape_turn(w, code):
    a = rev(w) if code % 2 else w
    n = (code // 2) % (len(w) + 1)
    return a[n:] + a[:n]


def multiple(w, c):
    return tape_turn(w, c % 64) * (c // 64 + 1)


def wrapped(w, t, depth):
    assert len(w) == len(t) + 2 * depth and w[depth : depth + len(t)] == t
    assert rev(w[:depth]) == w[depth + len(t) :]


def diag(a, b, c, d):
    first = multiple(a, d & 2047)
    second = multiple(b, (d >> 11) & 2047)
    conclusion = multiple(c, (d >> 22) & 2047)
    cut = (d >> 33) & 63
    assert cut <= min(len(first), len(second)) and rev(first[:cut]) == second[:cut]
    wrapped(second[cut:] + first[cut:], conclusion, d >> 39)


def replace(p, w, r, code):
    assert p
    a = p[0]
    e = rev(p[1:])
    z = simplify(t for y in w for t in (e if y == a else p[1:] if y == -a else (y,)))
    wrapped(z, multiple(r, code & 2047), code >> 11)


def axis(raw, t):
    shape = t >> 13
    idx = shape % 3
    form = (shape // 6) % 5
    m = (shape // 30) % 32 + 1
    n = (shape // 960) % 32
    assert idx == 0 or (idx == 1 and form == 0 and n == 0)
    a, b = [((1,), (2,)), ((2,), (1,))][idx]
    if (shape // 3) % 2:
        b = rev(b)
    w = (
        a * m + b * n,
        a * m + b + rev(a) * (n + 1) + rev(b),
        a * m + b + a * (n + 1) + rev(b),
        a * m + b + rev(a) * n + b,
        a * (m + n) + b + a * n + b,
    )[form] * (shape // 30720 + 1)
    assert orient(raw, t % 128) == conj(w, (t >> 7) % 64)


def site(t):
    return [(), (1,), (2,), (-1,), (-1, 2)][min(4, t)]


def global_check(w, t):
    if t % 2 == 0:
        axis(w, t // 2)
        return
    u = t >> 8
    if u % 2 == 0:
        rel = (3,) + site((u >> 1) % 8) + rev(site((u >> 4) % 8))
    else:
        n = (u >> 1) % 16
        signs = u >> 9
        path = tuple(
            (3 if j % 2 == 0 else 1) * (-1 if (signs >> j) & 1 else 1) for j in range(2 * n, -1, -1)
        )
        edge = site((u >> 6) % 8)
        rel = path + (rev(edge) if u & 32 else edge)
    assert orient(rel, (t >> 1) % 128) == w


def read_pair(a, b, z):
    codes = z >> 4
    ans = ()
    for _ in range(z % 16):
        ans += [a, rev(a), b, rev(b)][codes % 4]
        codes >>= 2
    assert not codes
    return simplify(ans)


def obstruction(s, w, r):
    if s == 3:
        global_check(w, r)
        return
    a, b = [((2,), (3,)), ((1,), (3,)), ((1,), (2,))][s]
    u, v, g, h = [(r >> (32 * j)) % (1 << 32) for j in range(4)]
    x = read_pair(a, b, u)
    y = read_pair(a, b, v)
    assert read_pair(x, y, g) == a and read_pair(x, y, h) == b
    k = r >> 128
    n = k & 31
    rel = x if not n else rev(y) + x + y + (x if k & 32 else rev(x)) * n
    assert orient(rel, k >> 6) == w


def load_book(root, d, z, nvars):
    g = f"horn{z}"
    book = Parsed(root / (g + "_book.lean"))
    term = book.fixed(g + "Term", 56, 320)
    words = [decode(term(i)) for i in range(nvars + 1)]
    assert words[:2] == [(), ()]
    txt = (d / "atoms.txt").read_text().splitlines()
    assert len(txt) == nvars
    for r, line in enumerate(txt, 1):
        i, w = line.split(" ", 1)
        assert int(i) == r and to_letters(w) == words[r]
    root_at = book.fixed(g + "Root", 128, 144)
    scope = book.fixed(g + "Scope", 2, 4096)
    stop = book.fixed(g + "Stop", 72, 256)
    rule = Parsed(root / (g + "_stops.lean")).fixed(g + "Blockers", 144, 128)
    checks = []
    for idx, line in enumerate((d / "stops.txt").read_text().splitlines()):
        i, s, t = line.split()
        w = decode(stop(idx))
        typ = scope(idx)
        assert idx == int(i) and typ == int(s) and w == to_letters(t)
        obstruction(typ, w, rule(idx))
        checks.append((typ, w))
    assert len(checks) == {71: 1162, 72: 1250}[z]
    fails(obstruction, 3, (), 0)
    print(
        z,
        "auxiliary relators",
        len(checks),
        "verified changes of generators",
        sum(s != 3 for s, _ in checks),
        flush=True,
    )
    return words, root_at, checks


def algebra(words, root_at, checks, row, packed):
    typ = packed & 3
    i, j, k = ((packed >> 2) & 4095, (packed >> 14) & 4095, (packed >> 26) & 4095)
    a, b = words[i], words[j]
    t = packed >> 38
    if typ <= 1:
        assert set(row) == {-i, -j, k}
        c = words[k]
        if typ == 0:
            diag(a, b, c, t)
        else:
            base = decode(root_at(t % 16384))
            t >>= 14
            r = tape_turn(a, t % 64)
            replace(r, b, base, (t >> 6) % 131072)
            replace(r, c, base, t >> 23)
    else:
        assert set(row) == {-i, -j}
        s, c = checks[k]
        if typ == 2:
            r = tape_turn(a, t % 64)
            if s != 3:
                assert r[0] == s + 1 and set(map(abs, r[1:])) <= {1, 2, 3} - {s + 1}
            replace(r, b, c, t >> 6)
        else:
            assert s == 3
            diag(a, b, c, t)


def match(a, b, p, t):
    assert orient(a + rev(b), t % 128) == p * (1 + (t >> 7))


def seeds(root, z, words, rows):
    g = f"horn{z}"
    seed = Parsed(root / (g + "_seeds.lean"))
    reason = seed.fixed(g + "Base", 64, 300)
    spot = seed.fixed(g + "Spots", 6, 256)
    option = seed.fixed(g + "Options", 40, 480)
    a = [(), (-1,), (3,), (3, -1)]
    b = [(), (1,), (2,)]
    c = [(), (-2,), (4,), (-2, 4) if z == 71 else (-2, 1, 4), (5,)]
    slots = [simplify(i + j + k) for i in a for j in b for k in c]
    groups = [(0, 1), (2, 3), (1,), (3,), (4,)]
    tips = [(-1,), (-1, 4) if z == 71 else (1, 4), c[1], c[3], c[4]]
    watches = [(t, u) for t in range(0, 4, 2) for u in (t + 1,)]
    for level in (0, 1):
        for j in range(4, 10, 2):
            for k in range(j + 2, 10, 2):
                watches.append((j + level, k + level))

    def blocked(k, i, p, t):
        r, h = divmod(k, 2)
        assert i < 60 and (i // 30 != h or i % 5 not in groups[r])
        goal = (3,) * h + tips[r]
        match(slots[i], goal, words[p], t)

    def forbid(index, d):
        row = rows[index]
        mode = d % 16
        p = (d >> 4) & 4095
        q = (d >> 16) & 4095
        i = (d >> 28) % 64
        j = (d >> 34) % 64
        if mode == 9:
            assert row == (-p,)
            global_check(words[p], d >> 28)
        elif mode == 8:
            assert row == (-p,) and i != j
            match(c[i], c[j], words[p], d >> 40)
        else:
            assert set(row) == {-p, -q}
            m, n = watches[mode]
            blocked(m, i, p, (d >> 40) % 4096)
            blocked(n, j, q, d >> 52)

    def cover(index, h, t):
        i = spot(index)
        typ = t & 3
        if not typ:
            assert h == i
        elif typ == 3:
            axis(slots[h] + rev(slots[i]), t >> 2)
        else:
            v = (t >> 2) % 4096
            match(slots[h], slots[i], words[v], (t >> 14) % 4096)
            if typ == 1:
                assert v in rows[index]
            else:
                r = t >> 26
                assert 29 <= r < len(rows) and rows[r] == (-v,)

    assert rows[0] == (1,) and not words[1]
    for i in range(29, len(rows)):
        forbid(i, reason(i - 29))
    hits = Counter(slots)
    assert sorted(spot(j) for j in range(1, 29)) == [i for i, x in enumerate(slots) if hits[x] == 1]
    kinds = Counter()
    for j in range(1, 29):
        assert min(rows[j]) > 0
        for h in range(60):
            packed = option(60 * (j - 1) + h)
            kinds[packed % 4] += 1
            cover(j, h, packed)
    fails(forbid, 29, 0)
    fails(cover, 1, (spot(1) + 1) % 60, 0)
    print(z, "negative seeds", len(rows) - 29, "cover checks", sorted(kinds.items()), flush=True)


def signed_mask(row):
    m = 0
    for value in row:
        assert 0 < abs(value) < 4096
        i = 2 * abs(value) + (value < 0)
        m |= 1 << i
    return m


def unpack_clauses(root, z):
    t = Parsed(root / f"horn{z}_db.lean")
    short = t.get(f"horn{z}Short", 40, 512)
    long = t.var(f"horn{z}Long", 13, 2048)

    def validate(num, row):
        v = short(num)
        if v >= 1 << 39:
            v = long(v - (1 << 39))
        enc = 0
        for a in reversed(row):
            enc = (enc << 13) + 2 * abs(a) + (a < 0)
        assert v == enc
        return signed_mask(row)

    return validate


def verify_source(d, rows, nvars):
    with (d / "formula.cnf").open() as f:
        p, tag, n, number = f.readline().split()
        assert p == "p" and tag == "cnf" and int(n) == nvars
        i = 1
        for line_no, line in enumerate(f, 1):
            if i < len(rows) and line == " ".join(map(str, rows[i])) + " 0\n":
                i += 1
    assert line_no == int(number) and i == len(rows)


def check_inputs(root, d, z):
    start = {71: 1437, 72: 1802}[z]
    with (d / "use.cnf").open() as f:
        p, tag, n, m = next(f).split()
        assert (p, tag) == ("p", "cnf")
        rows = [(1,)]
        for line in f:
            v = tuple(map(int, line.split()))
            assert not v[-1] and all(0 < abs(t) <= int(n) for t in v[:-1])
            rows.append(v[:-1])
    assert len(rows) == int(m) + 1
    validate = unpack_clauses(root, z)
    masks = [validate(i, row) for i, row in enumerate(rows)]
    fails(validate, 1, rows[1][1:])
    verify_source(d, rows, int(n))
    words, root_at, checks = load_book(root, d, z, int(n))
    seeds(root, z, words, rows[:start])
    idx = start
    stats = Counter()
    for num in range({71: 12, 72: 20}[z]):
        chunk = Parsed(root / f"horn{z}_a{num}.lean")
        g = f"horn{z}A{num}"
        first, size = chunk.interval(g)
        assert first == idx
        entry = chunk.fixed(g + "Data", 92, 200)
        if not num:
            fails(algebra, words, root_at, checks, rows[idx], 0)
        for k in range(size):
            v = entry(k)
            stats[v % 4] += 1
            algebra(words, root_at, checks, rows[idx], v)
            idx += 1
    assert idx == len(rows)
    print(z, "all input masks", idx, "algebra rules", sorted(stats.items()), flush=True)
    return masks, validate


def prove_rup(masks, goal, chain, proof):
    """Re-evaluate from signed masks. Require a genuine unit or terminal conflict."""
    assert len(chain) > 0
    off = goal
    for pos, j in enumerate(chain):
        assert 0 < j < len(masks)
        entry = proof & ((1 << 33) - 1)
        proof >>= 33
        literal = entry >> 20
        assert j == (entry % (1 << 20))
        unset = masks[j] & ~off
        if pos + 1 == len(chain):
            assert unset == 0 and not literal and not proof
        else:
            assert literal >= 2 and unset == 1 << literal and not (off >> (literal ^ 1) & 1)
            off |= 1 << (literal ^ 1)


def verify_steps(root, d, z, masks, validate):
    refs = 0
    initial = len(masks)
    with (d / "use.lrat").open() as trace:
        for num in range({71: 18, 72: 25}[z]):
            chunk = Parsed(root / f"horn{z}_p{num}.lean")
            g = f"horn{z}P{num}"
            first, size = chunk.interval(g)
            assert first == len(masks)
            ptr = chunk.get(g + "Range", 40, 512)
            value = chunk.var(g + "Trace", 33, 512)
            bound = int(re.search(rf"{g}Trace {first}\) (\d+)", chunk.src).group(1))
            for r in range(size):
                data = list(map(int, next(trace).split()))
                assert not data[-1] and data[0] == len(masks)
                k = data.index(0)
                row = data[1:k]
                chain = data[k + 1 : -1]
                co = ptr(r)
                assert co >> 26 == len(chain) <= bound
                goal = validate(data[0], row)
                proof = value(co)
                prove_rup(masks, goal, chain, proof)
                if not r:
                    fails(prove_rup, masks, goal, chain, proof ^ 1)
                    fails(prove_rup, masks, goal, chain[:-1], proof)
                refs += len(chain)
                masks.append(goal)
            if num % 8 == 7:
                print(z, "checked propagation through line", len(masks) - 1, flush=True)
        assert not trace.readline()
    assert masks[-1] == 0 and all(masks[:-1])
    assert (len(masks) - initial, refs) == {71: (193581, 7143403), 72: (241534, 9806416)}[z]
    print(
        z,
        "learned rows",
        len(masks) - initial,
        "verified hints",
        refs,
        "terminal empty clause",
        flush=True,
    )


def run(work):
    check_files(work)
    root = work / "generated"
    fails(consecutive, [(0, 1, 2), (2, 4, 1)], 1, 4)
    for z in (71, 72):
        d = work / str(z)
        masks, validate = check_inputs(root, d, z)
        verify_steps(root, d, z, masks, validate)
        del masks
    print(
        "PASS parallel proofs. Corrupt clauses, witnesses, propagation fields and deleted steps rejected."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, default=HERE / ".work" / "horn")
    run(p.parse_args().work.resolve())
