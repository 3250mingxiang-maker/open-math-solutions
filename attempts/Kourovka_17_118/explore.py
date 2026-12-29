"""Exact finite tests for Kourovka 17.118. Python 3, no external packages.
Run 'python -B explore.py'. All field operations are modulo the indicated prime.
"""
from itertools import product
from math import factorial
from collections import Counter
from pathlib import Path
import json


def words(cap):
    """Binary words with x- and y-counts at most cap, in length order."""
    return [''.join(t) for n in range(2 * cap + 1)
            for t in product('xy', repeat=n) if max(t.count('x'), t.count('y')) <= cap]


def norm(w, p):
    """sum_{j=0}^{p-1} (product_{a in w}(1+a))^j in truncated free algebra."""
    z, g = Counter(), Counter({'': 1})
    for j in range(p):
        z.update(g)
        if j == p - 1:
            break
        for x in w:
            for v, c in list(g.items()):
                if v.count(x) < p-1:
                    g[v+x] = (g[v+x] + c) % p
    return {v: c % p for v, c in z.items() if c % p}


def constraints(p):
    """Scalar equations for a functional on the free algebra, including all contexts."""
    cap = p - 1
    W = words(cap)
    for w in W:
        N = norm(w, p)
        target = int(bool(w.count('x') and w.count('y')))
        for context in W:
            if len(context) + cap > 2*cap:
                break
            for split in range(len(context)+1):
                u, v = context[:split], context[split:]
                row = {u+t+v: a for t, a in N.items()
                       if t.count('x') + context.count('x') <= cap and
                       t.count('y') + context.count('y') <= cap}
                b = 0 if context else target
                if row or b:
                    yield row, b


def find_certificate(p):
    """Exact Gaussian elimination. Free variables are set to zero."""
    piv = {}
    count = 0
    for row, b in constraints(p):
        count += 1
        while row:
            x = min(row, key=lambda k: (len(k), k))
            c = row.pop(x)
            if x not in piv:
                inv = pow(c, -1, p)
                piv[x] = ({k: a*inv % p for k, a in row.items()}, b*inv % p)
                break
            r, s = piv[x]
            b = (b-c*s) % p
            for k, a in r.items():
                t = (row.get(k, 0)-c*a) % p
                if t:
                    row[k] = t
                else:
                    row.pop(k, None)
        else:
            if b:
                print(f'p={p}: inconsistent restricted norm system at row {count}, rank {len(piv)}')
                return None
    sol = {}
    for x in sorted(piv, key=lambda k: (len(k), k), reverse=True):
        row, b = piv[x]
        c = (b - sum(a*sol.get(k,0) for k,a in row.items())) % p
        if c:
            sol[x] = c
    print(f'p={p}: {count} nonzero equations, {len(words(p-1))} unknowns, '
          f'rank {len(piv)}, certificate support {len(sol)}')
    return sol


def cycle_power(p, coeffs):
    """p-th power minus 1 in the truncated directed p-cycle algebra."""
    def mul(a,b):
        c = [0]*(p*p)
        for i in range(p):
            for j in range(1,p):
                for k in range(1,p-j+1):
                    idx = i*p+j+k-1
                    c[idx] = (c[idx] + a[i*p+j-1]*b[((i+j)%p)*p+k-1]) % p
        return c
    z = list(coeffs)
    for _ in range(p-1):
        z = mul(z,coeffs)
    return z


def cycle_test(p, exhaustive):
    """Exhaust the entire group for p=2,3 and the edge vectors for p=5."""
    total = bad = 0
    for v in product(range(p), repeat=p*p if exhaustive else p):
        if exhaustive:
            coeffs = v
        else:
            coeffs = [0]*(p*p)
            coeffs[::p] = v
        a = 1
        for x in coeffs[::p]:
            a = (a*x) % p
        z = cycle_power(p, coeffs)
        assert z == ([0]*(p-1)+[a])*p
        total += 1
        bad += (a != 0)
    assert bad == (p-1)**p * (p**(p*p-p) if exhaustive else 1)
    print(f'p={p} cycle: {total} {"elements" if exhaustive else "edge vectors"}, '
          f'{bad} with nonidentity power, forced index {p**p}')


def polarization_check(p):
    """Count the alternating sum producing the multilinear power function."""
    m = p-1
    freq = Counter()
    for v in product(range(p),repeat=m):
        lhs = sum((-1)**(m-sum(t))*pow(sum(a*b for a,b in zip(v,t)),m,p)
                  for t in product((0,1),repeat=m)) % p
        rhs = factorial(m)
        for x in v:
            rhs *= x
        assert lhs == rhs % p
        freq[lhs] += 1
    print(f'p={p} polarization: {sum(freq.values())} tuples, {sum(freq.values())-freq[0]} nonzero')


if __name__ == '__main__':
    for p in (2,3,5):
        cycle_test(p,p<=3)
        polarization_check(p)
    for p in (2,3,5):
        s = find_certificate(p)
        if s is not None:
            assert p == 5
            Path('norm5.json').write_text(json.dumps(s,indent=2,sort_keys=True)+'\n',encoding='ascii')
