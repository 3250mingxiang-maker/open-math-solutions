"""Find and replay certificates for paired Sylow generation.

Python 3.12, NumPy and SymPy. No random choice can turn a proper subgroup
into an accepted pair. Each acceptance has an orbit-stabilizer lower bound
equal to the order of the ambient projective group.
"""
from itertools import combinations_with_replacement
from math import lcm, prod
from random import Random
import argparse
import json

import numpy as np
from models import factors, field_size, model

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def order_of(g):
    seen = bytearray(len(g))
    k = 1
    for i, j in enumerate(g.tolist()):
        if not seen[i]:
            seen[i] = 1
            m = 1
            while j != i:
                seen[j] = 1
                m += 1
                j = g[j]
            k = lcm(k, m)
    return k


def power(g, e):
    h = np.arange(len(g))
    while e:
        if e & 1:
            h = h[g]
        g = g[g]
        e //= 2
    return h


def inverse(g):
    h = np.empty_like(g)
    h[g] = np.arange(len(g))
    return h


def orbit_tree(gens, x):
    """BFS tree. entry[y] gives an edge (z,i) with gens[i](z) = y."""
    d = len(gens[0])
    entry = [None]*d
    entry[x] = (x, -1)
    points = [x]
    for z in points:
        for i, g in enumerate(gens):
            y = g[z]
            if entry[y] is None:
                entry[y] = (z, i)
                points.append(y)
        if len(points) == d:
            break
    return entry, points


def lower_bound(gens, target, seed):
    """Return a chain witnessing target, or None (inconclusive).

    Given H=<gens>, choose b, compute |b^H| and pass to a SUBGROUP
    of H_b using actual Schreier generators. Their completeness is
    unnecessary for a lower bound. All ambient actions here are transitive.
    """
    rng = Random(seed)
    d = len(gens[0])
    ident = np.arange(d)
    if seed < -(1 << 48):
        # The individual root elements move few points compared with
        # products. Mix generators before sampling the stabilizers.
        stream = walk(gens, seed)
        gens = [next(stream) for _ in range(4)]
    sizes, base = [], []
    while target > 1:
        moved = np.flatnonzero(np.logical_or.reduce([g != ident for g in gens]))
        if not len(moved):
            return None
        # Random bases avoid building a long totally singular flag, whose
        # final pointwise stabilizer may have large elementary abelian rank.
        b = int(rng.choice(moved)) if seed < 0 else int(moved[0])
        entry, points = orbit_tree(gens, b)
        m = len(points)
        if (not base and m != d) or target % m:
            return None
        base.append(b)
        sizes.append(m)
        target //= m
        if target == 1:
            break
        reps = {b: ident}
        def rep(x):
            if x not in reps:
                y, word = x, []
                while y not in reps:
                    y, i = entry[y]
                    word.append(i)
                u = reps[y]
                for i in reversed(word):
                    u = gens[i][u]
                reps[x] = u
            return reps[x]
        new = []
        for _ in range(64):
            x, g = rng.choice(points), rng.choice(gens)
            h = inverse(rep(g[x]))[g[rep(x)]]
            assert np.array_equal(h[base], base)
            if not np.array_equal(h, ident):
                new.append(h)
                if len(new) == (24 if seed < -(1 << 48) else 12):
                    break
        if not new:
            return None
        gens = new
    return sizes


def walk(gens, seed):
    rng = Random(seed)
    pool = list(gens) + [inverse(g) for g in gens]
    h = np.arange(len(gens[0]))
    for step in range(10**7):
        i, j = rng.sample(range(len(pool)), 2)
        pool[i] = pool[i][pool[j]]
        h = h[pool[i]]
        if step >= 8*len(pool) and step % 3 == 0:
            yield h


def pool_of_elements(gens, primes, seed, N, limit=48):
    pool = {p: [] for p in primes}
    seen = {p: set() for p in primes}
    ident = np.arange(len(gens[0]))
    for i, g in enumerate(walk(gens, seed)):
        k = order_of(g)
        assert N % k == 0
        for p, e in factors(k).items():
            if p not in pool or len(pool[p]) >= limit:
                continue
            b = k//(p**e)
            h = power(g, b)
            key = h.tobytes()
            if key in seen[p]:
                continue
            seen[p].add(key)
            pool[p].append((int((h == ident).sum()), -e, [i, b], h))
        if all(len(v) >= limit for v in pool.values()) or i >= 2000:
            break
    for p, v in pool.items():
        v.sort(key=lambda t: t[:2])
        assert v, ('prime missing', p, N)
    return pool


def find_pair(pool, p, r, N, seed, spec, gens):
    rng = Random(seed)
    def pick(t, i):
        v = pool[t]
        if i < 10:
            return rng.choice(v[:min(10+i, len(v))])
        return rng.choice(v)
    if spec[0] == 'L' and p == r == field_size(spec[2])[0]:
        # model() lists upper elementary matrices followed by the (n,1)
        # root subgroup. Both sides are unitriangular in suitable bases.
        for i in range(20):
            s = -rng.getrandbits(40)
            if spec[1] >= 11:
                s -= 1 << 49
            chain = lower_bound(gens, N, s)
            if chain:
                return dict(primes=[p,r], elementary=True, words=[], seed=s,
                            chain=chain, trials=i+1)
    for i in range(90):
        x, y = pick(p, i), pick(r, i)
        if p == r and x[2] == y[2]:
            continue
        s = -rng.getrandbits(40)
        chain = lower_bound([x[3], y[3]], N, s)
        if chain:
            assert prod(chain) == N
            return dict(primes=[p,r], words=[[x[2]], [y[2]]], seed=s,
                        chain=chain, trials=i+1)
    # Some pairs require more than one generator per side. Try commuting
    # p-elements. For involutions, obtain a commuting involution by taking
    # the central involution of a dihedral subgroup of order divisible by 4.
    def abelian(t):
        for _ in range(300):
            x, y = rng.choice(pool[t]), rng.choice(pool[t])
            a, b = x[3], y[3]
            if x[2] == y[2]:
                continue
            if np.array_equal(a[b], b[a]):
                return [a,b], [x[2], y[2]]
            if t == 2 and x[1] == y[1] == -1:
                k = order_of(a[b])
                if k % 2 == 0:
                    return [a,power(a[b],k//2)], [x[2], [*y[2], k//2]]
        x = pick(t, 0)
        return [x[3]], [x[2]]
    for i in range(80):
        a, u = abelian(p)
        b, v = abelian(r)
        s = -rng.getrandbits(40)
        chain = lower_bound(a+b, N, s)
        if chain:
            assert prod(chain) == N
            return dict(primes=[p,r], words=[u,v], seed=s, chain=chain, trials=i+91)
    return None


def pairs(spec, N, scope):
    primes = list(factors(N))
    if scope == 'cross':
        primes = [p for p in primes if p not in (2, field_size(spec[2])[0])]
    return list(combinations_with_replacement(primes, 2))


def search(spec, scope):
    N, gens = model(*spec)
    seed = '/'.join(map(str, spec))
    targets = pairs(spec, N, scope)
    pool = pool_of_elements(gens, sorted(set(p for p,r in targets)), seed, N)
    records, missed = [], []
    for p, r in targets:
        result = find_pair(pool, p, r, N, f'{seed}/{p}/{r}', spec, gens)
        if result is None:
            missed.append([p,r])
        else:
            records.append(result)
    return dict(spec=spec, order=N, degree=len(gens[0]), scope=scope,
                certified=records, unresolved=missed)


def replay(data):
    spec = tuple(data['spec'])
    N, gens = model(*spec)
    assert N == data['order'] and len(gens[0]) == data['degree']
    needed = {w[0] for t in data['certified'] for side in t['words'] for w in side}
    samples = {}
    for i, g in enumerate(walk(gens, '/'.join(map(str, spec)))):
        if i in needed:
            samples[i] = g
        if len(samples) == len(needed):
            break
    done = []
    for t in data['certified']:
        ps = tuple(t['primes'])
        done.append(ps)
        if t.get('elementary'):
            assert spec[0] == 'L' and ps == (field_size(spec[2])[0],)*2
            assert not t['words'] and prod(t['chain']) == N
            assert lower_bound(gens, N, t['seed']) == t['chain']
            continue
        assert len(t['words']) == 2
        pair = []
        for p, words in zip(ps, t['words']):
            assert words and p in factors(N)
            side = []
            for w in words:
                a = power(samples[w[0]], w[1])
                if len(w) == 3:
                    a = power(side[0][a], w[2])
                assert set(factors(order_of(a))) == {p}
                assert all(np.array_equal(a[b], b[a]) for b in side)
                side.append(a)
            pair.extend(side)
        assert prod(t['chain']) == N
        assert lower_bound(pair, N, t['seed']) == t['chain']
    assert sorted(done + list(map(tuple, data['unresolved']))) == pairs(spec, N, data['scope'])
    return len(done)


def suite(name):
    if name == 'demo':
        return [('L',2,5), ('L',3,4), ('S',4,3), ('U',3,3), ('Sz',4,8),
                ('B',7,3), ('D+',8,2), ('D-',8,3), ('L',9,2)]
    if name == 'grid':
        specs = []
        def add(f, n, qs):
            specs.extend((f,n,q) for q in qs)
        pp = [q for q in range(2, 258) if len(factors(q)) == 1]
        add('L', 2, [q for q in pp if q>=4])
        for n, bound in [(3,49),(4,16),(5,8),(6,5),(7,4),(8,3),(9,3),
                         (10,2),(11,2),(12,2)]:
            add('L', n, [q for q in pp if q<=bound])
        for n, bound in [(3,17),(4,5),(5,3),(6,2),(7,2)]:
            add('U', n, [q for q in pp if q<=bound and (n,q)!=(3,2)])
        for n, bound in [(4,16),(6,5),(8,3),(10,2),(12,2)]:
            add('S', n, [q for q in pp if q<=bound and (n,q)!=(4,2)])
        add('B', 7, [3,5])
        add('B', 9, [3])
        for f in ('D+', 'D-'):
            add(f, 8, [2,3,4])
            add(f,10, [2,3])
            add(f,12,[2])
        add('Sz',4,[8,32])
        return specs
    raise ValueError(name)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('action', choices=['search','verify'])
    cli.add_argument('path')
    cli.add_argument('--suite', default='grid')
    cli.add_argument('--scope', default='all', choices=['cross','all'])
    args = cli.parse_args()
    if args.action == 'search':
        with open(args.path, 'w', encoding='utf8') as out:
            for spec in suite(args.suite):
                data = search(spec, args.scope)
                print(spec, data['degree'], len(data['certified']), 'unresolved',
                      data['unresolved'], flush=True)
                print(json.dumps(data, separators=(',',':')), file=out, flush=True)
    else:
        with open(args.path, encoding='utf8') as src:
            data = [json.loads(line) for line in src]
        assert [tuple(t['spec']) for t in data] == suite(args.suite)
        assert all(t['scope'] == args.scope for t in data)
        count = sum(map(replay, data))
        missing = sum(len(t['unresolved']) for t in data)
        print(f'Checked {len(data)} models and {count} unordered pairs. Unresolved: {missing}.')
        assert missing == 0


if __name__ == '__main__':
    main()
