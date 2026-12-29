"""Exact test of Sections 2 and 6 on a family with nonabelian Sylow subgroups.

Use H = SL_{p+1}(q), p odd, q prime, K = (q-1)_p >= p^2.
Induce a character of order K of the action of a line stabilizer on its line.
No stored character tables are used. Work in Z[X]/Phi_K(X).
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod, isqrt
import json
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def valuation_part(x, p):
    k = 1
    while x % p == 0:
        k *= p
        x //= p
    return k


def reduce_cyc(coeff, p):
    """Use a monic cyclotomic polynomial with p coefficients equal to 1."""
    K = len(coeff)
    h = K // p
    return tuple(coeff[i] - coeff[K-h + i % h] for i in range(K-h))


def example(p, q):
    assert prime(p) and p > 2 and prime(q)
    K = valuation_part(q-1, p)
    assert K >= p*p
    z = next(x for x in range(2, q) if pow(x, K, q) == 1 and pow(x, K//p, q) != 1)
    assert len({pow(z,i,q) for i in range(K)}) == K
    size = p * K**p
    n = p + 1
    assert prod(valuation_part(q**i-1, p) for i in range(2, n+1)) == size
    lines = [(q**i-1)//(q-1) for i in range(n+1)]
    deg = lines[n]
    index = deg * q**p
    assert deg % p == 1 and index % p == 1

    # A Sylow element is indexed by a in (Z/K)^p and a power j of a p-cycle.
    # The last coordinate acts by z^(-S), S = sum(a). All linear characters
    # factor through (S,j). Accumulate coefficient vectors in those fibers.
    names = ("chi", "StH_chi", "lambda_StL", "StL")
    sums = {t: [[[0]*K for _ in range(K)] for _ in range(p)] for t in names}
    fibers = [[0]*K for _ in range(p)]
    patterns = 0

    def visit(s, j, block, weight):
        nonlocal patterns
        patterns += 1
        fibers[j][s] += weight
        last = (-s) % K
        all_eig = block.copy()
        all_eig[last] += 1
        # Non-split blocks, if present, consist of just one irreducible
        # factor of odd degree p with multiplicity one, giving sign +1.
        def st(eig):
            return q ** sum(m*(m-1)//2 for m in eig.values())
        left, right = st(all_eig), st(block)
        for i, m in all_eig.items():
            # Each invariant line admits q^(m-1) invariant complements.
            # Removing one such line decreases the Steinberg exponent by m-1.
            complement = all_eig.copy()
            complement[i] -= 1
            induced = lines[m] * q**(m-1) * st(complement)
            assert left * lines[m] == induced
            sums["chi"][j][s][i] += weight * lines[m]
            sums["StH_chi"][j][s][i] += weight * induced
        sums["lambda_StL"][j][s][last] += weight * right
        sums["StL"][j][s][0] += weight * right

    for a in combinations_with_replacement(range(K), p):
        block = Counter(a)
        weight = factorial(p) // prod(factorial(m) for m in block.values())
        visit(sum(a) % K, 0, block, weight)
    for j in range(1, p):
        for s in range(K):
            # Characteristic polynomial of the monomial block is X^p-z^s.
            block = Counter(i for i in range(K) if (p*i-s) % K == 0)
            assert len(block) == (0 if s % p else p)
            visit(s, j, block, K**(p-1))
    assert all(w == K**(p-1) for row in fibers for w in row)
    assert sum(map(sum, fibers)) == size

    def counts(t):
        high = total = 0
        nonzero = 0
        for u in range(K):
            for v in range(p):
                vec = [0]*K
                for j in range(p):
                    for s in range(K):
                        phase = (u*s + (K//p)*v*j) % K
                        for i, c in enumerate(sums[t][j][s]):
                            vec[(i-phase) % K] += c
                reduced = reduce_cyc(vec, p)
                assert not any(reduced[1:]) and reduced[0] % size == 0
                multiplicity = reduced[0] // size
                assert multiplicity >= 0
                total += multiplicity
                if u % p:
                    high += multiplicity
                    nonzero += int(multiplicity != 0)
        return dict(total=total, high=high, distinct_high=nonzero)

    mult = {t: counts(t) for t in names}
    st_l = q**(p*(p-1)//2)
    st_h = q**(n*(n-1)//2)
    for t, dimension in zip(names, (deg, st_h*deg, st_l, st_l)):
        assert (mult[t]["total"] - dimension) % p == 0
    assert mult["StL"]["high"] % p == 0
    assert mult["lambda_StL"]["high"] % p == st_l % p
    assert mult["StH_chi"]["high"] % p == index*mult["lambda_StL"]["high"] % p != 0
    # On diag(z,1,...,1,z^-1), chi is [p-1]_q + zeta_K + zeta_K^-1.
    def value(k):
        vec = [0]*K
        vec[0] = lines[p-1]
        vec[k % K] += 1
        vec[-k % K] += 1
        return reduce_cyc(vec, p)
    assert value(1) != value(1+K//p)
    assert [k for k in range(K) if k % p and value(k) == value(1)] == [1, K-1]
    return dict(p=p, q=q, K=K, z=z, sylow_order=size, patterns=patterns, degree=deg,
                Levi_index=index, witness_index=2, linear_counts=mult)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    results = [example(p,q) for p,q in [(3,19), (3,109), (5,101)]]
    out = json.dumps(results, indent=2) + "\n"
    Path(__file__).with_name("local_results.json").write_text(out, encoding="utf-8")
    print(out, end="")

