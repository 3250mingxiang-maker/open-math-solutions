"""Compare power-map records to the complete export and check multiplier data.
Run next to independent.jsonl and tables.jsonl with Python 3.10+.
"""
from collections import Counter
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import json

D = Path(__file__).resolve().parent
SPORADIC = set("M11 M12 M22 M23 M24 J1 J2 J3 J4 HS McL Suz Co1 Co2 Co3 Ru ON He HN Ly Th Fi22 Fi23 F3+ B M".split())
OTHER = set("A5 A6 A7 A8 L3(2) L3(4) U4(2) U4(3) U6(2) S6(2) O7(3) O8+(2) Sz(8) G2(3) G2(4) F4(2) 2E6(2) 2F4(2)' L2(8) U3(3)".split())


def multiplier(s):
    factors = []
    for part in s.strip("()").split("x") if s else []:
        n, _, power = part.partition("^")
        factors.extend([int(n)] * int(power or 1))
    return sorted(factors)


def order_hist(factors):
    return Counter(lcm(*(n // gcd(n, i) for n, i in zip(factors, v)))
                   for v in product(*(range(n) for n in factors)))


def subgroup_number(factors):
    # Products of coprime Sylow factors. For C_p^2 and C_4^2 use
    # the numbers of subgroups by order, namely (1,p+1,1) and (1,3,7,3,1).
    count = 1
    for n, r in Counter(factors).items():
        if r == 1:
            count *= sum(n % i == 0 for i in range(1, n+1))
        else:
            assert r == 2 and n in (2, 3, 4)
            count *= 15 if n == 4 else n+3
    return count


def verify():
    high, tables, cov, expected = {}, {}, {}, {}
    for line in (D/'tables.jsonl').read_text().splitlines():
        row = json.loads(line)
        if row[0] == 'table':
            _, name, size, z, o, weights, degrees, conds = row
            assert name not in tables
            tables[name] = size, z, len(o), o, weights
        elif row[0] == 'test':
            _, i, p, a, j, x, pc, values, good = row
            assert (name,i,p) not in expected
            expected[name,i,p] = degrees[i-1], a, good
    seen = {}
    finished = False
    for line in (D/'independent.jsonl').read_text().splitlines():
        row = json.loads(line)
        assert not finished
        if row[0] == 'cover':
            _, name, sz, n, zorders, kernels, label = row
            base = name.split('.')[-1]
            assert base not in cov and base in SPORADIC | OTHER
            factors = multiplier(label)
            assert factors == multiplier(name.rpartition('.')[0])
            assert (sz, len(zorders), n) == tables[name][:3]
            assert prod(factors) == len(zorders) and order_hist(factors) == Counter(zorders)
            central = [i for i, w in enumerate(tables[name][4],1) if w == 1]
            assert [tables[name][3][i-1] for i in central] == zorders
            assert tables[base][0] * len(zorders) == sz
            assert len(kernels) == len({tuple(c) for c, _ in kernels}) == subgroup_number(factors)
            assert all(set(c) <= set(central) and 1 in c and 0 < nr <= n for c,nr in kernels)
            assert [central,tables[base][2]] in kernels
            cov[base] = dict(cover=name, multiplier=label or '1', order=sz, rows=n,
                             center_orders=zorders, kernels_and_quotient_row_counts=kernels)
        elif row[0] == 'high':
            _,name,i,degree,p,a,good = row
            assert (name,i,p) not in high
            high[name,i,p] = degree,a,good
        elif row[0] == 'table':
            _, name, n, eligible, nhigh = row
            assert n == tables[name][2] and name not in seen
            seen[name] = n,eligible,nhigh
        else:
            assert row == ['done',322]
            finished = True
    assert finished and seen.keys() == tables.keys() and len(seen) == 322
    assert high == expected and len(high) == 1849
    assert set(cov) == SPORADIC | OTHER and len(cov) == 46 and len(SPORADIC) == 26
    assert tuple(map(sum,zip(*seen.values()))) == (34640,46998,592)
    counts = Counter()
    uncaught = []
    failures = []
    for (name,i,p),(degree,a,good) in high.items():
        if degree % p:
            counts[name] += 1
            if not good:
                uncaught.append([name,i,p])
        elif not good:
            failures.append([name,i,p])
    assert not uncaught and sum(counts.values()) == 592
    assert all(counts[t] == seen[t][2] for t in tables)
    assert len(failures) == 511 and ['L6(2)',21,3] in failures
    assert high['L6(2)',21,3] == (9765,2,[])
    for base,record in cov.items():
        t = record['cover']
        record['eligible_high'] = [[i,p,a,good] for (name,i,p),(degree,a,good) in high.items()
                                   if name == t and degree%p]
        assert len(record['eligible_high']) == (3 if t == 'L2(8)' else 0)
    for i in (3,4,5):
        d,a,good = high['L2(8)',i,3]
        assert (d,a) == (7,2) and good and all(tables['L2(8)'][3][j-1] == 9 for j in good)
    summary = dict(cover_tables=len(cov), sporadic=len(SPORADIC),
                   kernels=sum(len(t['kernels_and_quotient_row_counts']) for t in cov.values()),
                   tables=len(seen), high_pairs=len(high), eligible_high=sum(counts.values()),
                   eligible_failures=uncaught, ineligible_failures=len(failures))
    (D/'cover_inventory.json').write_text(json.dumps(dict(summary=summary,covers=cov),indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    verify()
