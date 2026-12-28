"""Portable CPU replay of both saved GF(7)^3 geometry enumerations.
This uses only arbitrary-precision integers and direct point incidence. The
device-dependent cuda_peak_reserved entry is deliberately not validated.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import combinations, product
from pathlib import Path
import json


def dot(x, y):
    return (x[0]*y[0]+x[1]*y[1]+x[2]*y[2]) % 7


def main():
    pts = list(product(range(7), repeat=3))
    lines = [x for x in pts[1:] if next(i for i in x if i) == 1]
    planes = {n: sum(1 << i for i, x in enumerate(pts) if not dot(n, x)) for n in lines}
    assert len(planes) == 57 and all(m.bit_count() == 49 for m in planes.values())
    free, single = [], []
    squares = {x*x % 7 for x in range(1, 7)}
    for t in pts:
        u = v = 0
        for i, x in enumerate(pts):
            d = [(a-b) % 7 for a, b in zip(x, t)]
            if 0 in d:
                continue
            k = sum(y in squares for y in d)
            if k in (1, 2):
                u |= 1 << i
            if k == 1:
                v |= 1 << i
        assert (u.bit_count(), v.bit_count()) == (162, 81)
        free.append(u)
        single.append(v)
    tests = []
    for axis in lines:
        through = [n for n in lines if not dot(n, axis)]
        cuts = [n for n in lines if dot(n, axis)]
        assert (len(through), len(cuts)) == (8, 49)
        # Intersections of two different planes through the axis are all the axis.
        a = planes[through[0]] & planes[through[1]]
        assert a.bit_count() == 7
        base = []
        for ns in combinations(through, 4):
            x, y, z, w = (planes[n] for n in ns)
            base.append(((x | y | z | w) ^ a, ns))
        for normal in cuts:
            for m, ns in base:
                tests.append((m & ~planes[normal], axis, normal, ns))
    assert len(tests) == 195510 and all(m.bit_count() == 144 for m, *_ in tests)
    for filename, translates in (("rank3_gpu.json", free), ("orbit7.json", single)):
        histogram = [0]*145
        for m, *_ in tests:
            for k in translates:
                histogram[(m & k).bit_count()] += 1
        d = json.loads(Path(filename).read_text(encoding="utf-8"))
        assert sum(histogram) == d["cases"] == 67_059_930
        assert {str(k): v for k, v in enumerate(histogram) if v} == d["histogram"]
        good = [i for i, n in enumerate(histogram) if n]
        assert (min(good), max(good)) == (d["minimum"], d["maximum"])
        item = next((axis, normal, ns, t)
                    for m, axis, normal, ns in tests for t, k in zip(pts, translates)
                    if (m & k).bit_count() == min(good))
        assert json.loads(json.dumps(item)) == [
            d["axis"], d["complement_normal"], d["plane_normals"], d["shift"]]
        print(filename, sum(histogram), "configurations, range", min(good), max(good),
              "full histogram and first minimum agree")


if __name__ == "__main__":
    main()
