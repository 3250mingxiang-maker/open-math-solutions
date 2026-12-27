"""Exhaustive paired Sylow counts. Uses no search certificates.

Permutations act on the right and are padded by fixed points to allow
composition with bytes.translate. Normal closures are checked directly.
"""
from collections import Counter
from itertools import combinations_with_replacement
import json
from models import model

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


ONE = bytes(range(256))


def inverse(g):
    y = bytearray(256)
    for i, j in enumerate(g):
        y[j] = i
    return bytes(y)


def conjugate(x, g, gi):
    return gi.translate(x).translate(g)


def closure(gens, cutoff=None):
    queue = [ONE]
    found = {ONE}
    for x in queue:
        for a in gens:
            y = x.translate(a)
            if y not in found:
                found.add(y)
                if cutoff is not None and len(found) > cutoff:
                    return None
                queue.append(y)
    return found


def basis(elements):
    gens = []
    H = {ONE}
    for x in sorted(elements):
        if x not in H:
            gens.append(x)
            H = closure(gens)
            if len(H) == len(elements):
                break
    assert H == elements
    return gens


def conjugacy_class(x, gens):
    moves = [(g, inverse(g)) for g in gens]
    seen, queue = {x}, [x]
    for y in queue:
        for g, gi in moves:
            z = conjugate(y, g, gi)
            if z not in seen:
                seen.add(z)
                queue.append(z)
    return seen


def check_simple(G, gens):
    assert len(G) > 1
    todo = G - {ONE}
    sizes = []
    while todo:
        C = conjugacy_class(next(iter(todo)), gens)
        assert C <= todo
        todo.difference_update(C)
        sizes.append(len(C))
        # Generate the normal closure by successively adding conjugates.
        H = {ONE}
        selected = []
        for x in C:
            if x not in H:
                selected.append(x)
                H = closure(selected)
                if len(H) == len(G):
                    break
        assert H == G
    return sorted(sizes)


def prime_powers(n):
    """Trial division also proves primality of every remaining divisor."""
    p = 2
    while n > 1:
        if n % p == 0:
            m = 1
            while n % p == 0:
                n //= p
                m *= p
            yield p, m
        p += 1


def sylow(G, inv, p, m):
    H = {ONE}
    gens = []
    while len(H) < m:
        for g in G:
            if g in H:
                continue
            if not all(conjugate(a, g, inv[g]) in H for a in gens):
                continue
            x = g
            for _ in range(p-1):
                x = x.translate(g)
            if x in H:
                gens.append(g)
                K = closure(gens)
                assert len(K) == p * len(H)
                H = K
                break
        else:
            raise AssertionError('failed Sylow extension')
    assert len(H) == m
    N = {g for g in G if all(conjugate(a, g, inv[g]) in H for a in gens)}
    assert H <= N
    return H, gens, basis(N), len(N)


def conjugate_subgroups(H, gens, moves, inv):
    H = frozenset(H)
    queue = [H]
    groups = {H: gens}
    for K in queue:
        for g in moves:
            L = frozenset(conjugate(x, g, inv[g]) for x in K)
            if L not in groups:
                queue.append(L)
                groups[L] = [conjugate(a, g, inv[g]) for a in groups[K]]
    return groups


def exact(spec):
    expected, perms = model(*spec)
    assert len(perms[0]) <= 256
    generators = [bytes(g.tolist()) + ONE[len(g):] for g in perms]
    G = closure(generators)
    n = len(G)
    assert n == expected
    gens = basis(G)
    classes = check_simple(G, gens)
    inv = {g: inverse(g) for g in G}
    primes = dict(prime_powers(n))
    all_sylows, normalizers, P = {}, {}, {}
    for p, m in primes.items():
        H, P[p], normalizers[p], norm_order = sylow(G, inv, p, m)
        all_sylows[p] = conjugate_subgroups(H, P[p], gens, inv)
        count = len(all_sylows[p])
        assert count * norm_order == n and count % p == 1
    rows = []
    for p, r in combinations_with_replacement(primes, 2):
        pending = set(all_sylows[r])
        counts = Counter()
        orbit_count = 0
        while pending:
            H = next(iter(pending))
            S = all_sylows[r][H]
            orbit = conjugate_subgroups(H, S, normalizers[p], inv)
            assert orbit.keys() <= pending
            pending.difference_update(orbit)
            orbit_count += 1
            # A proper subgroup has index >= the largest prime divisor
            # by faithfulness of the coset action of a simple group.
            K = closure(P[p]+S, n//max(primes))
            size = n if K is None else len(K)
            assert n % size == 0
            counts[size] += len(orbit)
        assert sum(counts.values()) == len(all_sylows[r])
        assert counts[n] > 0, (spec, p, r, counts)
        rows.append(dict(p=p, r=r, orbits=orbit_count, total=len(all_sylows[r]),
                         good=counts[n], join_orders=dict(sorted(counts.items()))))
    return dict(spec=spec, order=n, nonidentity_class_sizes=classes,
                sylow_counts={p:len(v) for p,v in all_sylows.items()}, pairs=rows)


if __name__ == '__main__':
    specs = [('L',2,q) for q in [4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32]]
    specs += [('L',3,3), ('U',3,3), ('L',3,4), ('L',4,2), ('S',4,3), ('U',4,2), ('Sz',4,8)]
    with open('counts.jsonl', 'w', encoding='utf8') as out:
        for spec in specs:
            result = exact(spec)
            print(json.dumps(result, separators=(',', ':')), file=out, flush=True)
            print(spec, result['order'], len(result['pairs']), 'pairs verified', flush=True)
