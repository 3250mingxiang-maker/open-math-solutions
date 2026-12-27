"""Compute exact coset derangement proportions from literal GAP CTblLib data.

Read a pinned archive without unpacking it or evaluating any GAP code.
This is a scan of recorded fusions, not a test of database completeness.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import re
import tarfile
import urllib.request

ARCHIVE = Path(__file__).resolve().parent / Path("ctbllib-1.3.11.tar.gz")
URL = "https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/" + ARCHIVE.name
DIGEST = "f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434"
TITS = "2F4(2)'"


def read_tables():
    if not ARCHIVE.exists():
        with urllib.request.urlopen(URL, timeout=120) as r:
            data = r.read()
        assert sha256(data).hexdigest() == DIGEST
        ARCHIVE.write_bytes(data)
    assert sha256(ARCHIVE.read_bytes()).hexdigest() == DIGEST
    simple, cent, fusions, maxes = set(), {}, [], {}
    with tarfile.open(ARCHIVE, "r:gz") as t:
        for member in t:
            if not re.fullmatch(r"[^/]+/data/cto\w+\.tbl", member.name):
                continue
            s = t.extractfile(member).read().decode("latin1").replace("\\\n", "")
            s = re.sub(r"(?m)^#.*$", "", s)
            simple.update(re.findall(r'^ARC\("([^"]+)","isSimple",true\);', s, re.M))
            for g, names in re.findall(r'^ARC\("([^"]+)",\s*"maxes",\s*\[((?:\s*"(?:[^"\\]|\\.)*"\s*,?)*)\]\);', s, re.M):
                maxes[g] = re.findall('"([^"]+)"', names)
            for g, vec in re.findall(
                r'^MOT\("([^"]+)",\s*\[(?:\s*"(?:[^"\\]|\\.)*"\s*,?)*\],\s*\[([0-9,\s]+)\],', s, re.M
            ):
                c = list(map(int, vec.split(",")))
                assert g not in cent and all(c[0] % z == 0 for z in c)
                assert sum(c[0] // z for z in c) == c[0], g
                cent[g] = c
            for h, g, vec in re.findall(
                r'^ALF\("([^"]+)",\s*"([^"]+)",\s*\[([0-9,\s]+)\](?=,|\))', s, re.M
            ):
                fusions.append((h, g, list(map(int, vec.split(",")))))
    assert len(fusions)==len({(h,g,tuple(v)) for h,g,v in fusions}), "duplicate literal fusion"
    return simple, cent, fusions, maxes


def main():
    simple, cent, fusions, maxes = read_tables()
    rows = []
    for h, g, f in fusions:
        if g not in simple or g not in cent or cent[g][0] < 60:
            continue
        if f[0] != 1 or f.count(1) != 1 or g == h:
            continue  # quotient maps have nontrivial kernel
        c = cent[g]
        assert 1 <= min(f) and max(f) <= len(c)
        missing = sorted(set(range(1, len(c)+1)) - set(f))
        if not missing:
            continue
        if h in cent:
            b = cent[h]
            assert len(b) == len(f) and c[0] % b[0] == 0 and b[0] < c[0]
            assert all(c[j-1] % z == 0 for j, z in zip(f, b))
            # The induced trivial character must be nonnegative integral.
            fixed = [F(0) for _ in c]
            for j, z in zip(f, b):
                fixed[j-1] += F(c[j-1], z)
            assert all(x.denominator == 1 for x in fixed)
            assert sum(x/z for x, z in zip(fixed, c)) == 1
        count = sum(c[0] // c[j-1] for j in missing)
        rows.append(dict(group=g, subgroup=h, order=c[0], literal_source=h in cent,
                         listed_maximal=h in maxes.get(g, []), absent=missing,
                         count=count, delta=str(F(count, c[0]))))
    assert (len(rows),len({r["group"] for r in rows}),sum(r["listed_maximal"] for r in rows),
            sum(r["literal_source"] for r in rows)) == (1262,108,778,896)
    assert sum(r["group"]=="O7(3)" and r["subgroup"]=="O7(3)M11" and
               r["listed_maximal"] and r["delta"]=="15141031/32752512" for r in rows)==1
    rows.sort(key=lambda r: (F(r["delta"]), r["group"], r["subgroup"]))
    print("literal injective fusions", len(rows), "simple targets", len({r['group'] for r in rows}),
          "listed maximal", sum(r['listed_maximal'] for r in rows))
    print("both centralizer vectors", sum(r["literal_source"] for r in rows))
    for r in rows[:12]:
        print(r["group"], r["subgroup"], r["delta"], r["count"], "/", r["order"])
    print("Tits listed maxes", maxes[TITS])
    for g, value in {"L3(2)": "2/7", "L3(4)": "2/7", "U3(3)": "39/112",
                     "U3(5)": "25/63", TITS: "89/325", "U4(2)": "31/80",
                     "U4(3)": "9559/23328", "U5(2)": "1168/2673",
                     "U6(2)": "67559/168960", "S4(4)": "3263/8160",
                     "S4(5)": "599/1300", "S8(2)": "3547381/10967040"}.items():
        rr = [r for r in rows if r["group"] == g and r["listed_maximal"]]
        assert {r["subgroup"] for r in rr} == set(maxes[g])
        assert min(F(r["delta"]) for r in rr) == F(value)
        print("maximal label check",g,len(rr),"maps",len(maxes[g]),"labels with repetitions",value)
    equality = [r for r in rows if F(r["delta"]) == F(89,325)]
    assert len(equality) == 1 and equality[0]["group"] == TITS
    assert equality[0]["absent"] == [8,14,17,18]
    assert [cent[TITS][i-1] for i in equality[0]["absent"]] == [50,10,13,13]
    for g in ["A5", "A6", "A7", "A8", "A9", "A10", "A11", "A12", "A13", "A14", "A15", "A16", TITS]:
        rr = [r for r in rows if r["group"] == g and r["listed_maximal"]]
        print(g, len(rr), "/", len(maxes.get(g, [])), "min", rr[0]["delta"] if rr else "-",
              "missing", sorted(set(maxes.get(g, [])) - {r["subgroup"] for r in rr}))
    Path("atlas_scan.json").write_text(json.dumps(rows, indent=1) + "\n", encoding="utf8")
    assert any(r["group"] == TITS and r["delta"] == "89/325" and r["literal_source"] for r in rows)
    assert F(rows[0]["delta"]) >= F(89, 325)


if __name__ == "__main__":
    main()
