"""An irreducible degree-eight example with actual noncore Sylow 3-minima.

All matrix calculations are modulo 5. A product of reduced 8 by 8 matrices
has unreduced entries at most 128. No floating point linear algebra is used.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
from pathlib import Path
import json

import numpy as np

eye = np.eye(8, dtype=np.int16)
unit = np.eye(2, dtype=np.int16)


def key(x):
    return (x % 5).astype(np.int16).tobytes()


def tensor(x, y, z):
    return np.kron(np.kron(x, y), z) % 5


def perm(s):
    basis = list(product([0, 1], repeat=3))
    dest = [basis.index(tuple(v[j] for j in s)) for v in basis]
    return eye[:, dest]


def generate(gens, expected):
    seen = {key(eye): eye}
    queue = [eye]
    while queue:
        a = queue.pop()
        for b in gens:
            mat = a @ b % 5
            i = key(mat)
            if i not in seen:
                queue.append(mat)
                seen[i] = mat
                assert len(seen) <= expected
    assert len(seen) == expected
    return list(seen.values())


def rref(rows):
    # Integer elimination; pivot columns index the leading rows in order.
    w = rows.copy() % 5
    piv = []
    for j in range(w.shape[1]):
        i = len(piv)
        candidates = np.flatnonzero(w[i:, j])
        if candidates.size:
            k = i + int(candidates[0])
            w[[i,k]] = w[[k,i]]
            w[i] = w[i]*pow(int(w[i,j]), -1, 5) % 5
            c = w[:, j:j+1].copy()
            c[i] = 0
            w = (w-c*w[i]) % 5
            piv.append(j)
    assert not np.any(w[len(piv):])
    return w, piv


def fixed(g):
    w, piv = rref(g-eye)
    free = [j for j in range(8) if j not in piv]
    vectors = np.zeros((5**len(free),8), dtype=np.int16)
    if free:
        vectors[:,free] = np.array(list(product(range(5),repeat=len(free))), dtype=np.int16)
    vectors[:,piv] = (-vectors @ w[:len(piv)].T) % 5
    assert np.all((vectors @ g.T - vectors) % 5 == 0)
    return set(map(key, vectors))


def centers_in(W, elements):
    table = np.stack(W)
    for a in elements:
        check = np.all((table @ a - a @ table) % 5 == 0, axis=(1,2))
        yield frozenset(map(int,np.flatnonzero(check)))


def distribution(counts):
    return [[v, m] for v, m in sorted(Counter(counts).items())]


def main():
    i = np.array([[2, 0], [0, 3]], dtype=np.int16)
    j = np.array([[0, 1], [4, 0]], dtype=np.int16)
    t = (3*(-unit+i+j+i@j)) % 5
    c = (i-j) % 5
    assert np.array_equal(t @ t @ t % 5, unit)
    assert np.array_equal(c @ t % 5, t @ t @ c % 5)
    assert np.array_equal(c @ c % 5, 3*unit)
    assert np.array_equal(i @ j % 5, -j @ i % 5)

    def on_factors(x):
        return [tensor(*[x if a==b else unit for a in range(3)]) for b in range(3)]

    qgens = on_factors(i) + on_factors(j)
    shift = perm([2, 0, 1])
    swap = perm([1, 0, 2])
    diag = tensor(c,c,c)
    tgens = on_factors(t)+[shift]
    F0 = generate(qgens,128)
    F = generate(qgens+[2*eye],256)
    T = generate(tgens,81)
    L = generate(qgens+[diag,swap],1024)
    assert len(rref(np.array(F0).reshape(128,-1))[1]) == 64
    assert len(set(map(key,L)) & set(map(key,T))) == 1
    assert all(np.array_equal(x @ x @ x @ x % 5,eye) for x in F0)

    # T normalizes both F's, the two extra matrices normalize T and F.
    for group, extra in ((F0,tgens), (F,tgens+[swap,diag]), (T,[swap,diag])):
        arr = np.stack(group)
        for x in extra:
            assert set(map(key,arr @ x)) == set(map(key,x @ arr))
    assert np.array_equal(diag @ diag % 5,2*eye)
    assert np.array_equal(diag @ swap, swap @ diag)
    # R=F T <swap,diag>. Distinctness of the L T products is also a
    # check of the group order, independently of a projective description.
    products = set()
    tt = np.stack(T)
    for a in L:
        products.update(map(key,a @ tt))
    assert len(products) == 1024*81
    assert set(map(key,F)) <= set(map(key,L))

    # Since F is normal, the 2-intersection contains F. Check the
    # four outer cosets modulo F on the normal Sylow 3-subgroup of R/F.
    outer = [eye, diag, swap, diag @ swap % 5]
    stab_sizes = list(map(len,centers_in(outer,T)))
    assert min(stab_sizes)==1
    # Directly check the corresponding intersection in the matrix group.
    g = T[stab_sizes.index(1)]
    left, right = np.stack(L) @ g, g @ np.stack(L)
    assert (set(map(key,left)) & set(map(key,right))) == set(map(key,np.stack(F) @ g))

    # Section 31 allows the full normalizing 2-group, with field image
    # trivial here. Compute its fixed sets without the core restriction.
    full_bad = set()
    extended = []
    for a in outer:
        subgroup = [b @ a % 5 for b in F]
        inv = [b for b in subgroup if key(b)!=key(eye) and key(b@b)==key(eye)]
        sets = [fixed(b) for b in inv]
        for s in sets:
            full_bad.update(s)
        extended.append([len(inv), distribution(map(len,sets))])
    assert len(full_bad) < 5**8

    details = {}
    for name,normal in (("central_product",F0),("with_scalars",F)):
        stab = list(centers_in(T,normal))
        distinct = set(stab)
        minimal = {x for x in distinct if not any(y < x for y in distinct)}
        assert len(minimal)==12 and {len(x) for x in minimal}=={3}
        assert set.intersection(*(set(x) for x in distinct))=={0}
        invol = [a for a in normal if key(a)!=key(eye) and key(a @ a)==key(eye)]
        bad = set()
        for h in invol:
            bad.update(fixed(h))
        hits = []
        for x in minimal:
            h, k = (T[u] for u in sorted(x) if u)
            assert key(h @ h)==key(k) and key(h @ k)==key(eye)
            forbidden = fixed(h)
            assert forbidden==fixed(k)
            hits.append(len(forbidden))
        guaranteed = 5**8-len(bad)-max(hits)
        assert guaranteed > 0
        details[name] = dict(kernel_order=len(normal), involutions=len(invol),
            stab_order_histogram=distribution(map(len,stab)), distinct_intersections=len(distinct),
            minima=len(minimal), fixed_vectors_3=distribution(hits),
            nonfree_vectors_2=len(bad), simultaneous_lower=guaranteed)
    report = dict(field=5,degree=8,matrix_span=64,
        acting_orders=[128*81,len(products)],affine_orders=[5**8*128*81,5**8*len(products)],
        stabilizer_order_mod_scalars=distribution(stab_sizes), models=details,
        full_normalizer_2=dict(order=len(L),involution_fixed_counts=extended,
                               nonfree_vectors=len(full_bad)))
    print(json.dumps(report,sort_keys=True))
    Path("noncore8.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
