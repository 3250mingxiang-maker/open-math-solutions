"""Local certificates for PSL(2,q) with arbitrary outer and permutation action.

No table of automorphism groups is used. Independently cross-checked in GAP.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
import json
from pathlib import Path

from psl2_cells import PSL, factors


def power(m, a, n):
    x = 1
    for _ in range(n):
        x = m[x][a]
    return x


def group_orbits(universe, maps):
    unseen = set(universe)
    while unseen:
        x = min(unseen)
        todo = [x]
        found = {x}
        for y in todo:
            for fn in maps:
                z = fn(y)
                if z not in found:
                    found.add(z)
                    todo.append(z)
        assert found <= unseen
        unseen.difference_update(found)
        yield frozenset(found)


def outer(G, p):
    """Build U and representatives in its normalizer of a Sylow of Out(S)."""
    q, m, k = G.q, G.M, range(G.q)
    r, = factors(q)
    deg = 1
    while r**deg < q:
        deg += 1
    assert r**deg == q
    images = [power(m, x, r) for x in k]
    frob = [G.ind[tuple(images[x] for x in h)] for h in G.elements]
    assert sorted(frob) == list(G.G)
    generators = [frob]
    size = G.fac[p]
    if (q,p) == (8,3):
        # Find a Sylow 3-subgroup normalized by field Frobenius.
        T = G.sylow(3)
        U = next(Y for x in G.G if (Y := G.conj(x,T)) == frozenset(frob[a] for a in Y))
    elif (q,p) == (16,2):
        U = frozenset(G.ind[1,b,0,1] for b in k)
    else:
        assert p == 2 and q in (9,25,49) and size == factors(q-1)[2]
        v = next(x for x in range(1,q) if power(m,x,size//2)==G.N[1]
                 and power(m,x,size)==1)
        assert v not in {m[t][t] for t in k}
        w = m[v].index(1)
        diagonal = [G.ind[a,m[v][b],m[w][c],d] for a,b,c,d in G.elements]
        assert sorted(diagonal) == list(G.G)
        generators.append(diagonal)
        T = [G.ind[power(m,v,i),0,0,power(m,w,i)] for i in range(size//2)]
        J = G.ind[0,1,G.N[1],0]
        U = G.times(T, [G.one,J])
    assert len(U) == size and G.times(U,U) == U
    for aut in generators:
        assert frozenset(aut[h] for h in U) == U
        # Each automorphism is given by its explicit matrix formula above.
        assert all(aut[G.m(h,x)] == G.m(aut[h],aut[x]) for h in U for x in G.G)
    b = factors(deg * (1+q%2))[p]
    cells = G.cells(U,U)
    keys = {x:j for j,C in enumerate(cells) for x in bits(C)}
    assert len(keys) == sum(C.bit_count() for C in cells) == size**2 * len(cells)
    actions = []
    for g in generators:
        a = []
        for C in cells:
            j, = {keys[g[x]] for x in bits(C)}
            a.append(j)
        assert sorted(a) == list(range(len(cells)))
        actions.append(a.__getitem__)
    orbits = list(group_orbits(range(len(cells)), actions))
    assert all(b % len(x) == 0 for x in orbits)
    counts = dict(sorted(Counter(map(len, orbits)).items()))
    regular = [sum(cells[j] for j in O) for O in orbits if len(O) == b]
    assert all(x.bit_count() == b*size**2 for x in regular)
    row = dict(q=q,p=p,inner_sylow=size,outer_sylow=b,inner_cells=len(cells),
               orbit_lengths=counts,free_orbits=len(regular),
               excluded=G.n-len(regular)*b*size**2)
    return row, regular


def bits(c):
    while c:
        b = c & -c
        yield b.bit_length()-1
        c -= b


def check_eight(G, A):
    # Normalize the two Sylows at p=3. Use orbits of its outer C3 on colors.
    # At 2 and 7 the outer p-groups are trivial.
    assert len(A) == 2
    B,C = G.parts(2),G.parts(7)
    assert len(B)==81 and len(C)==36**2
    histogram = Counter()
    for a in A:
        for y in B:
            vals = [b & a for b in y]
            for z in C:
                ok = sum(sum((x & c).bit_count() >= 2 for c in z) >= 2 for x in vals)
                histogram[ok] += 1
    return dict(order=[3,2,7],first_choices=len(A),pairs_per_first=len(B)*len(C),
                options_at_second=dict(sorted(histogram.items())))


def check_seventeen():
    G = PSL(17)
    P = G.sylow(2)
    X = G.cells(P,P)
    assert len(X) == 6
    ans = {}
    for p in [3,17]:
        U = G.sylow(p)
        S = {G.conj(t,U) for t in G.G}
        # P acts on the left and on the right, preserving each X-cell.
        # Use the complete set of P-orbit representatives on both sides.
        rep = []
        while S:
            t = min(S,key=sorted)
            orbit = {G.conj(g,t) for g in P}
            assert orbit <= S
            S -= orbit
            rep.append(t)
        bound = loss = 0
        for L,R in product(rep, repeat=2):
            cells = G.cells(L,R)
            for a in X:
                sizes = [(a & c).bit_count() for c in cells]
                bound = max(bound, max(sizes))
                loss = max(loss, a.bit_count()-sum(sizes))
        ans[p] = dict(orbit_reps=len(rep),max_cell=bound,max_excluded=loss)
    return ans


def compute():
    rows = []
    for q,p in [(8,3),(9,2),(16,2),(25,2),(49,2)]:
        G = PSL(q)
        row, free = outer(G,p)
        print(row,flush=True)
        rows.append(row)
        if q == 8:
            eight = check_eight(G, free)
            print(eight,flush=True)
    seventeen = check_seventeen()
    print('17',seventeen,flush=True)
    assert [a['free_orbits'] for a in rows] == [2,0,3,22,39]
    assert eight['options_at_second'] == {7:209952}
    assert seventeen == {3:dict(orbit_reps=13,max_cell=22,max_excluded=8),
                         17:dict(orbit_reps=3,max_cell=42,max_excluded=64)}
    return dict(outer=rows, eight=eight, seventeen=seventeen)


if __name__ == '__main__':
    out = compute()
    Path('outer_cells.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
