"""Round 2. A finite lemma on the four coordinates in F_25.

Pure Python, integer arithmetic. No group libraries or prior round data.
Run with python -B signed_labels.py.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter, deque
from itertools import combinations, permutations, product
import json
from pathlib import Path


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def mask(items):
    x = 0
    for i in items:
        x |= 1 << i
    return x


def vector_spaces():
    """Enumerate all row spaces of RREF matrices over F3, including 0."""
    spaces = {}
    for d in range(5):
        for piv in combinations(range(4), d):
            entries = [(i,j) for i in range(d) for j in range(piv[i]+1,4)
                       if j not in piv]
            for vals in product(range(3), repeat=len(entries)):
                B = [[int(j == x) for j in range(4)] for x in piv]
                for (i,j),x in zip(entries, vals):
                    B[i][j] = x
                S = mask(vi[tuple(sum(c[i]*B[i][j] for i in range(d)) % 3
                                  for j in range(4))]
                         for c in product(range(3), repeat=d))
                assert S not in spaces and S.bit_count() == 3**d
                spaces[S] = tuple(vi[tuple(row)] for row in B)
    assert Counter(map(len,spaces.values())) == {0:1,1:40,2:130,3:40,4:1}
    return spaces


V = list(product(range(3), repeat=4))
vi = {v:i for i,v in enumerate(V)}
W = [(p,s) for p in permutations(range(4))
     if p[0]//2 == p[1]//2 and p[2]//2 == p[3]//2
     for s in product((1,-1), repeat=4)]
wi = {w:i for i,w in enumerate(W)}
act = [[vi[tuple(s[i]*x[p[i]] % 3 for i in range(4))] for x in V]
       for p,s in W]
mul = [[wi[tuple(q[j] for j in p),tuple(s[i]*t[p[i]] for i in range(4))]
        for q,t in W] for p,s in W]
assert len(wi) == 128 and act[0] == list(range(81))
assert len(set(map(tuple,act))) == 128
assert all(act[k] == [act[i][a] for a in act[j]]
           for i,row in enumerate(mul) for j,k in enumerate(row))
point = [mask(i for i,row in enumerate(act) if row[v] == v) for v in range(81)]


def all_subgroups():
    """Ascend through all index-two inclusions, using normalizing cosets."""
    inv = [row.index(0) for row in mul]
    todo = deque([1])
    groups = {1}
    while todo:
        H = todo.popleft()
        el = list(indices(H))
        assert all((H >> mul[i][j]) & 1 for i in el for j in el)
        scanned = H
        for x in range(1,len(W)):
            if scanned >> x & 1:
                continue
            xH = mask(mul[x][h] for h in el)
            scanned |= xH
            if (H >> mul[x][x]) & 1 and all(H >> mul[mul[x][g]][inv[x]] & 1 for g in el):
                K = H | xH
                assert K.bit_count() == 2*len(el)
                if K not in groups:
                    groups.add(K)
                    todo.append(K)
        assert scanned == (1 << 128)-1
    return groups


def main():
    spaces = vector_spaces()
    groups = all_subgroups()
    counts = Counter()
    total = Counter()
    lo = 82
    profile = Counter()
    coverage = {}
    failed = []
    for S,B in spaces.items():
        norm = mask(i for i,row in enumerate(act) if all(S >> row[v] & 1 for v in B))
        ker = mask(i for i,row in enumerate(act) if all(row[v] == v for v in B))
        # Distinct Frobenius pairs, with nonzero characters on S.
        cols = [tuple(V[v][j] for v in B) for j in range(4)]
        if len({tuple(c*x%3 for x in col) for c in (1,-1) for col in cols}) != 8:
            continue
        assert ker == 1
        total['separating_spaces'] += 1
        for H in sorted(groups):
            if H & ~norm:
                continue
            total['invariant_pairs'] += 1
            stabs = set(H & point[v] for v in indices(S))
            mins = {K for K in stabs if all(K == L or K & L != L for L in stabs)}
            assert mins and all(any(K & L == L for L in mins) for K in stabs)
            for K in sorted(mins):
                if K not in coverage:
                    coverage[K] = sum(K & m == 1 for m in point)
                size = coverage[K]
                counts[(len(B),K.bit_count())] += 1
                profile[len(B), K.bit_count(), size] += 1
                assert len(B) == 4 or (K.bit_count() <= 2 and size >= 54)
                assert size >= 24
                lo = min(lo,size)
                if size == 0:
                    failed.append([B,list(indices(H)),list(indices(K))])
    # Exhibit equality on the full space at the all-ones vector.
    K = point[vi[(1,)*4]]
    assert K.bit_count() == 8 and all(K & m != m or m == K for m in point)
    assert sum(m & K == 1 for m in point) == 24
    report = dict(group_order=len(W), subgroups=len(groups),
                  subgroup_orders=dict(sorted(Counter(i.bit_count() for i in groups).items())),
                  subspaces=len(spaces), **total, tests=sum(counts.values()),
                  distinct_K=len(coverage), min_regular_labels=lo,
                  counts_dim_order_tests=[[*k,v] for k,v in sorted(counts.items())],
                  profile_dim_order_regular_count=[[*k,v] for k,v in sorted(profile.items())],
                  failures=len(failed), example_failure=failed[:1])
    print(json.dumps(report, sort_keys=True))
    assert not failed and lo == 24
    Path('signed_labels.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()
