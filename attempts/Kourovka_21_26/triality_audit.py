"""Recalculate triality.json on ordinary flags. Imports no submission code."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter, deque
from copy import deepcopy
from functools import cache
from itertools import product
from pathlib import Path
import json

import numpy as np


def integral(a):
    return np.asarray(a, dtype=np.int32)


E = integral(np.identity(8, dtype=np.int32))
base = integral([[0,0,0,1,2,0,0,0],
                 [0,0,1,0,0,2,0,0],
                 [0,0,1,1,1,1,0,0],
                 [0,0,1,2,2,1,0,0],
                 [0,1,0,0,0,0,2,0],
                 [1,0,0,0,0,0,0,2],
                 [1,1,0,0,0,0,1,1],
                 [1,2,0,0,0,0,2,1]])


def projective(g):
    # Canonicalize matrices one at a time for generator closure.
    if g[0, np.flatnonzero(g[0])[0]] == 2:
        g = (3-g) % 3
    return g.tobytes()


def closure():
    h = E.copy()
    for i in range(0,8,2):
        h[i,i+1], h[i+1,i], h[i+1,i+1] = 1, 1, -1
    d = E.copy()
    d[0,0] = -1
    gen = [h, d]
    for k in range(3):
        t = 1<<k
        perm = [i^t if i<2*t else i for i in range(8)]
        gen.append(E[perm])
    mat = [E]
    known = {projective(E)}
    for a in mat:
        for b in gen:
            z = a@b % 3
            ident = projective(z)
            if ident not in known:
                mat.append(z)
                known.add(ident)
    assert len(mat) == 2**15
    inv = [x for x in mat[1:] if projective(x@x % 3) == projective(E)]
    assert len(inv) == 1615
    return integral(mat), integral(inv)


def vector_index(g):
    return g@integral([3**i for i in range(8)])


def prepare(P):
    lines = integral([x for x in product((-1,0,1), repeat=8)
                      if sum(a*a for a in x) in (3,6) and next(i for i in x if i)==1])
    assert len(lines)==1120
    index = np.full(6561,-1,dtype=np.int16)
    seq = np.arange(1120)
    index[vector_index(lines % 3)] = seq
    index[vector_index((-lines) % 3)] = seq
    perms = np.empty((1120,len(P)),dtype=np.int16)
    for i in range(0,len(P),256):
        mats = P[i:i+256].transpose(0,2,1)
        acts = index[vector_index(lines@mats % 3)]
        assert np.all(np.sort(acts,axis=1)==seq)
        perms[:,i:i+256] = acts.T
    return index, perms


def geometry(P):
    index, perms = prepare(P)
    coords = [integral([v for v in product(range(3),repeat=n)
                        if any(v) and next(a for a in v if a)==1]) for n in range(1,5)]
    all_matrices = np.arange(len(P))

    def orbit(b):
        # Canonical nested sets of singular projective points, and
        # multiplicity of this minimum under the projective 2-group.
        assert np.array_equal(b.T@b % 3,E[:,::-1])
        remaining = all_matrices
        key = []
        for n, coeff in enumerate(coords,1):
            points = index[vector_index(coeff@b[:,:n].T % 3)]
            assert points.min()>=0 and len(set(points))==len(coeff)
            images = perms[points[:,None],remaining]
            images.sort(axis=0)
            live = np.arange(len(remaining))
            for row in images:
                values = row[live]
                a = values.min()
                key.append(int(a))
                live = live[values==a]
            remaining = remaining[live]
        return tuple(key),len(remaining)

    frames = []
    weights = []
    labels = {}
    def number(b):
        key, stab = orbit(b)
        assert len(key)==58 and 16%stab==0
        if key not in labels:
            labels[key] = len(labels)
            frames.append(b)
            weights.append(16//stab)
        i = labels[key]
        assert weights[i]*stab==16
        return i

    number(base)
    edges = []
    for b in frames:
        row = []
        for i,j in ((0,1),(1,2),(2,3),(2,4)):
            nb = []
            for c in (-1,0,1):
                t = b.copy()
                t[:,j] += c*b[:,i]
                t[:,7-i] -= c*b[:,7-j]
                t[:,[i,j,7-i,7-j]] = t[:,[j,i,7-j,7-i]]
                nb.append(number(t % 3))
            row.append(nb)
        edges.append(row)
    assert len(frames)==343
    assert sorted(Counter(weights).items()) == [(1,9),(2,63),(4,117),(8,99),(16,55)]
    assert sum(weights)==2275
    print("Ordinary flags",sum(weights)*2048,"projective orbits",len(frames),
          "weights",sorted(Counter(weights).items()))
    return frames, weights, edges


lie = []
for r in range(8):
    for s in range(r+1,8):
        if r+s>7:
            X = np.zeros_like(E)
            X[r,s] = 1
            X[7-s,7-r] = -1
            lie.append(X)
lie = integral(lie)
assert len(lie)==12


@cache
def stabilizer(key):
    mon = integral(key).reshape(8,8)
    assert np.all((mon!=0).sum(axis=0)==1)
    assert np.all((mon!=0).sum(axis=1)==1)
    assert np.array_equal(mon@mon % 3, int((mon@mon)[0,0]%3)*E)
    vectors = (lie@mon-mon@lie).reshape(12,64) % 3
    pivots = {}
    for row in vectors:
        while row.any():
            i = int(np.flatnonzero(row)[0])
            if i not in pivots:
                pivots[i] = row*row[i] % 3
                break
            row = (row - pivots[i]*row[i]) % 3
    return 3**(12-len(pivots))


def energy(b,invol):
    a = b.T[::-1]@invol@b % 3
    numbers = np.arange(len(invol))
    w = np.zeros_like(a)
    for r in reversed(range(8)):
        c = np.argmax(a[:,r]!=0,axis=1)
        d = a[numbers,r,c]
        assert d.min()>0
        w[numbers,r,c] = d
        # Add multiples of this row to earlier rows to clear the pivot column.
        multiplier = (d[:,None]*a[numbers,:r,c]) % 3
        a[:,:r] = (a[:,:r]-multiplier[:,:,None]*a[:,r:r+1]) % 3
    sign = w[:,7].sum(axis=1)
    w = w * sign[:,None,None] % 3
    counts = Counter(tuple(x.ravel()) for x in w)
    return sum(stabilizer(x)*int(k)**2 for x,k in counts.items())


def lengths():
    # Signed permutations of the four axes. Length is computed directly
    # by counting inversions in the positive roots of D4.
    axes = np.eye(4,dtype=np.int32)
    roots = [axes[i]+d*axes[j] for i in range(4)
             for j in range(i+1,4) for d in (1,-1)]
    pos = set(map(tuple, roots))
    simples = [axes[i]-axes[i+1] for i in range(3)] + [axes[2]+axes[3]]
    gen = [axes-np.outer(a,a) for a in simples]
    queue = deque([("",axes)])
    seen = set()
    words = []
    while queue:
        word, b = queue.popleft()
        if b.tobytes() in seen:
            continue
        seen.add(b.tobytes())
        assert sum(tuple(b@r) not in pos for r in roots)==len(word)
        words.append(word)
        for i,g in enumerate(gen,1):
            queue.append((word+str(i),b@g))
    assert len(words)==192
    return words


def independent():
    P, invol = closure()
    frames, weights, edges = geometry(P)
    val = [energy(b,invol) for b in frames]
    hist = Counter()
    for a,k in zip(val,weights):
        hist[a] += k
    assert len(hist)==228
    print("Distinct centralizer calculations",stabilizer.cache_info().currsize,
          "energy levels",len(hist),"extremes",min(val),max(val))
    # Check detailed balance, then multiply the integral adjacency
    # operators on ordinary flags. No division at any stage.
    n = len(frames)
    for j in range(4):
        mat = [Counter(row[j]) for row in edges]
        for i in range(n):
            for l,m in mat[i].items():
                assert weights[i]*m == weights[l]*mat[l][i]
    rows = []
    for word in lengths():
        values = val
        for a in word[::-1]:
            values = [sum(values[i] for i in row[int(a)-1]) for row in edges]
        half = sum(k*y*y for k,y in zip(weights,values))
        rows.append([word,max(values),half])
    assert max(val)==758623
    for m in (10,11,12):
        z = max(v for word,v,_ in rows if len(word)==m)
        assert z < 183000*3**m
        print("Maximum numerator for length",m,z)
    return {"cosets":sum(weights),"involutions":len(invol),
            "energy":[list(row) for row in sorted(hist.items())],"words":sorted(rows)}


def check(x,expected):
    # JSON serialization here distinguishes integral data from 1.0 and true.
    assert json.dumps(x,sort_keys=True)==json.dumps(expected,sort_keys=True)


def main():
    cert = json.loads(Path("triality.json").read_text(encoding="utf-8"))
    answer = independent()
    check(cert,answer)
    for j in range(4):
        broken = deepcopy(cert)
        if j==0:
            broken["energy"][0][1] += 1
        if j==1:
            broken["words"].pop()
        if j==2:
            max((r for r in broken["words"] if len(r[0])==10),
                key=lambda r:r[1])[1] -= 1
        if j==3:
            broken["words"][-1][2] += 1
        try:
            check(broken,answer)
        except AssertionError:
            continue
        raise RuntimeError("corruption accepted")
    print("All 192 word rows and the complete histogram agree. Rejected four mutations.")


if __name__=="__main__":
    main()
