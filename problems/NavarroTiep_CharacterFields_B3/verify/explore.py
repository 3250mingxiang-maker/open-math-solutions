"""Independent integer-arithmetic checks of the GAP table export, Python 3.10+.

The library supplies the rows, class orders and conductors.  Check the wild
lower bound on the global conductor and recompute each local field index.
"""
from collections import Counter, defaultdict
from functools import cache
from math import gcd, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


@cache
def factors(n):
    assert n >= 1
    fs = {}
    d = 2
    while d * d <= n:
        while not n % d:
            fs[d] = fs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fs[n] = 1
    return fs


@cache
def basis(m, i):
    """Reduce zeta_m^i in a tensor product of prime-power power bases."""
    terms = {(): 1}
    for p, a in factors(m).items():
        q = p**a
        h = q // p
        e = i * pow(m // q, -1, q) % q
        if e < q - h:
            terms = {v + (e,): w for v, w in terms.items()}
        else:
            terms = {v + (e - j*h,): -w for v, w in terms.items()
                     for j in range(1, p)}
    return tuple(terms.items())


def conjugate(encoded, k):
    m, coeff = encoded
    assert len(coeff) == m and gcd(k, m) == 1 and all(type(x) is int for x in coeff)
    result = defaultdict(int)
    for i, value in enumerate(coeff):
        if value:
            for v, w in basis(m, i*k % m):
                result[v] += value*w
    return tuple(sorted((v, w) for v, w in result.items() if w))


@cache
def local_index(p, a, m, coeff):
    """Count the stabilizer in the entire Galois group, including its tame part."""
    q = p**a
    assert q % m == 0
    x = (m, coeff)
    z = conjugate(x, 1)
    stabilizer = sum(conjugate(x, k) == z for k in range(1, m + 1) if gcd(m, k) == 1)
    phi_m = (m - m//p) if m > 1 else 1
    phi_q = q - q//p
    assert phi_m % stabilizer == 0 and phi_q % phi_m == 0
    return (phi_q // phi_m) * stabilizer


def check(path):
    names = set()
    expected = set()
    totals, hits, controls = Counter(), Counter(), Counter()
    by_prime, indices = Counter(), Counter()
    successful_tables, control_tables = set(), set()
    example, missed, above = [], [], []
    done = False
    with path.open(encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            assert not done
            if r[0] == "version":
                version = r[1:]
            elif r[0] == "table":
                assert not expected
                _, name, size, center, orders, weights, degrees, conductors = r
                assert name not in names and size > center == weights.count(1)
                names.add(name)
                assert len(orders) == len(degrees) == len(weights) == len(conductors)
                assert sum(d*d for d in degrees) == size == sum(weights)
                assert degrees.count(1) == 1 and orders[0] == 1
                assert all(size % (o*w) == 0 for o,w in zip(orders,weights))
                exponent = lcm(*orders)
                primes = sorted(p for p in factors(exponent) if p != 2)
                totals["rows"] += len(degrees)
                for i, (d,c) in enumerate(zip(degrees, conductors),1):
                    assert exponent % c == 0
                    for p in primes:
                        if d % p:
                            totals["eligible_table_row_prime_triples"] += 1
                            totals["eligible_a_le_1"] += int(c % (p*p) != 0)
                        if c % (p*p) == 0:
                            expected.add((i,p))
            elif r[0] == "test":
                _, i, p, a, j, x, pc, values, gap_witnesses = r
                expected.remove((i,p))
                q = p**a
                d, c = degrees[i-1], conductors[i-1]
                assert a >= 2 and c % q == 0 and (c//q) % p
                m = x[0]
                assert m % q == 0 and c % m == 0 and orders[j-1] % m == 0
                # Fix the prime-to-p roots and the layer below q.
                k = 1 + (q//p) * (m//q)
                assert conjugate(x,k) != conjugate(x,1)
                assert pc == [h for h,o in enumerate(orders,1) if set(factors(o)) <= {p}]
                assert len(pc) == len(values) and values[0] == [1,[d]]
                inds = {}
                for h, (n, coeff) in zip(pc, values):
                    assert orders[h-1] % n == 0 and q % n == 0
                    inds[h] = local_index(p,a,n,tuple(coeff))
                good = [h for h in pc if inds[h] % p]
                assert good == gap_witnesses
                t = dict(table=name, row=i, degree=d, p=p, a=a, conductor=c,
                         global_class=j, global_order=orders[j-1])
                if d % p:
                    hits["tested"] += 1
                    by_prime[f"{p}^{a}"] += 1
                    if good:
                        successful_tables.add(name)
                        h = min(good, key=lambda h: (orders[h-1], inds[h], h))
                        indices[str(inds[h])] += 1
                        hits["witnesses"] += 1
                        hits["least_order_above_q"] += int(orders[h-1] > q)
                        if orders[h-1] > q:
                            above.append(dict(t, witness=h, order=orders[h-1], index=inds[h]))
                        hits["one_witness_class"] += int(len(good) == 1)
                        if len(example) < 2 or name not in {e["table"] for e in example}:
                            example.append(dict(t, witness=h, order=orders[h-1], index=inds[h]))
                    else:
                        missed.append(t)
                else:
                    controls["tested"] += 1
                    if not good:
                        controls["failures"] += 1
                        control_tables.add(name)
                        if name == "L6(2)" and "near" not in locals():
                            near = dict(t, local_indices=sorted(set(inds.values())))
            elif r[0] == "done":
                assert not expected and len(names) == r[1]
                done = True
            else:
                raise ValueError(r[0])
    assert done and hits["tested"] + totals["eligible_a_le_1"] == totals["eligible_table_row_prime_triples"]
    assert hits["tested"] == hits["witnesses"] + len(missed)
    assert controls["failures"] and "L6(2)" in control_tables
    return dict(gap_ctbllib=version, table_ids=len(names), **totals, hard_cases=dict(hits),
                hard_case_table_ids=len(successful_tables), levels=dict(by_prime),
                witness_indices=dict(indices), counterexample_candidates=missed,
                outside_hypothesis=dict(controls), control_table_ids=sorted(control_tables),
                L6_control=near, above_q=above, examples=example)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    results = check(ROOT / "tables.jsonl")
    (ROOT / "search_results.json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:v for k,v in results.items() if k not in ("examples", "above_q")},indent=2))
    if results["counterexample_candidates"]:
        raise SystemExit(1)
