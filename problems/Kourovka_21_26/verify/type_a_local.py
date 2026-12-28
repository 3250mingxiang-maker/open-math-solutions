"""Small type A exceptions by direct finite-field geometry, independent of GAP."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json
import numpy as np


def components(perms, size):
    # The generators are permutations of a finite set. A forward orbit is full.
    labels = np.full(size,-1,dtype=np.int32)
    orbits = []
    for g in perms:
        assert np.array_equal(np.sort(g),np.arange(size))
    for i in range(size):
        if labels[i] >= 0:
            continue
        j = len(orbits)
        seen = [i]
        labels[i] = j
        for v in seen:
            for g in perms:
                z = int(g[v])
                if labels[z] < 0:
                    labels[z] = j
                    seen.append(z)
                else:
                    assert labels[z] == j
        orbits.append(np.array(seen,dtype=np.int32))
    return orbits,labels


def orthogonal_sets(adj,n):
    # List the cliques of size n once each, in increasing order of vertices.
    blocks = [sum(1<<int(j) for j in np.flatnonzero(v)) for v in adj]
    def generate(mask,tup):
        while mask:
            x = mask&-mask
            mask ^= x
            i = x.bit_length()-1
            if len(tup) == n-1:
                yield tup+(i,)
            else:
                yield from generate(mask & blocks[i],tup+(i,))
    return generate((1<<len(adj))-1,())


# F4 = F2[w] with w^2+w+1 = 0. Entries in the order 0,1,w,w+1.
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.int16)
bar = np.array([0,1,3,2],dtype=np.int16)


def mul4(a,b):
    return np.bitwise_xor.reduce(M[a[:,:,None],b[None,:,:]],axis=1)


def unipotents(n,unitary):
    I = np.eye(n,dtype=np.int16)
    if not unitary:
        for i,j in combinations(range(n),2):
            for x in [1,2]:
                g = I.copy()
                g[i,j] = x
                yield g
        return
    h = n//2
    assert n == 2*h
    B = np.vstack([np.hstack([I[:h,:h],I[:h,:h]]),
                   np.hstack([2*I[:h,:h],3*I[:h,:h]])])
    J = np.roll(I,h,axis=1)
    assert np.array_equal(mul4(mul4(B,bar[B.T]),I),J)
    # In the new coordinates the Hermitian form pairs the two halves.
    inv = mul4(bar[B.T],J)
    assert np.array_equal(mul4(B,inv),I)
    gens = []
    for i in range(h):
        x = I.copy()
        x[i+h,i] = 1
        gens.append(x)
    for i,j in combinations(range(h),2):
        for a in [1,2]:
            x = I.copy()
            x[i+h,j],x[j+h,i] = a,bar[a]
            gens.append(x)
            x = I.copy()
            x[i,j],x[j+h,i+h] = a,bar[a]
            gens.append(x)
    for x in gens:
        assert np.array_equal(mul4(mul4(x,J),bar[x.T]),J)
        yield mul4(mul4(inv,x),B)


def frames(n):
    # n=3 uses all points of the plane and general linear bases.
    # n=4,5 uses orthogonal frames with an oriented triple at the front.
    # n=6 uses completely unordered orthogonal frames.
    unitary = n != 3
    I = np.eye(n,dtype=np.int16)
    V = np.array([v for v in product(range(4),repeat=n) if
                  next((a for a in v if a),0)==1 and
                  (not unitary or sum(a!=0 for a in v)%2)],dtype=np.int16)
    m = len(V)
    assert m == {3:21,4:40,5:176,6:672}[n]
    w = 4**np.arange(n,dtype=np.int64)
    index = np.full(4**n,-1,dtype=np.int32)
    for a in range(1,4):
        index[M[a,V]@w] = np.arange(m)
    def linear(g):
        p = index[mul4(V,g)@w]
        assert np.array_equal(np.sort(p),np.arange(m))
        return p
    if not unitary:
        bases = []
        for a,b,c in combinations(range(m),3):
            if c not in [index[(V[a]^M[x,V[b]])@w] for x in (1,2,3)]:
                bases.append((a,b,c))
    else:
        bases = list(orthogonal_sets(mul4(V,bar[V.T]) == 0,n))
    if n == 6:
        words = np.asarray(bases,dtype=np.int32)
    else:
        orders = [p for p in permutations(range(n)) if p[0] == min(p[:3])]
        words = np.concatenate([np.asarray(bases,dtype=np.int32)[:,p] for p in orders])
    size = len(words)
    assert size == {3:2240,4:320,5:56320,6:157696}[n]
    assert m**n < 2**63
    weights = m**np.arange(n,dtype=np.int64)
    keys = words@weights
    seq = np.argsort(keys)
    words = words[seq]
    keys = keys[seq]
    assert np.all(keys[:-1] < keys[1:])
    def move(g,domain=words):
        out = linear(g)[domain]
        if n == 6:
            out.sort(axis=1)
        else:
            shift = np.argmin(out[:,:3],axis=1)
            for j in (1,2):
                a = shift == j
                out[a,:3] = np.roll(out[a,:3],-j,axis=1)
        k = out@weights
        ids = np.searchsorted(keys,k)
        assert np.array_equal(keys[ids],k)
        return ids
    diag = [I.copy() for _ in range(n)]
    for i,g in enumerate(diag):
        g[i,i] = 2
    if n == 6:
        autos = [diag[0],np.roll(I,1,axis=0),I[[1,0,2,3,4,5]]]
        subgroup = 3**5*factorial(6)
    else:
        autos = diag + [I[[1,2,0]+list(range(3,n))]]
        subgroup = 3**n
    A,labels = components([move(g) for g in autos],size)
    assert all(subgroup%len(x) == 0 for x in A)
    if n == 5:
        assert sum(len(x) == 243 for x in A) == 192
        return dict(double=sorted(Counter(len(x)*subgroup for x in A).items()))
    U,uids = components([move(g) for g in unipotents(n,unitary)],size)
    N = 2**(n*(n-1)//2) if unitary else 4**3
    sizes = np.array([len(x) for x in U],dtype=np.int64)
    assert (N%sizes == 0).all()
    if n == 6:
        good = np.concatenate([x for x in A if len(x)%2187 == 0])
        assert len(good) == 65610
        rows = []
        for x in U:
            matrix = V[words[x[0]]]
            good_at_x = move(matrix,words[good])
            count = np.bincount(uids[good_at_x],minlength=len(U))
            rows.append(count*(N//sizes))
        data = np.array(rows,dtype=np.int64)
        assert np.array_equal(data,data.T)
        assert int(data.min()) > 4*11 and len(U) == 46
        return dict(frames=[sorted(map(len,A)),sorted(Counter(map(len,U)).items()),
                            int(data.min()),int(data.max()),int(data.sum()),int((data**2).sum())])
    # For each orbit representative y use an inverse frame matrix. The
    # double-coset color of a moved frame is its orbit under the reference P.
    free = np.array([len(x) == subgroup for x in A])
    rows = []
    for x in U:
        matrix = V[words[x[0]]]
        if unitary:
            inverse = bar[matrix.T]
        else:
            z = np.arange(3)
            inverse = np.empty_like(I)
            for i in z:
                for j in z:
                    v = np.delete(z,j)
                    t = np.delete(z,i)
                    inverse[i,j] = M[matrix[v[0],t[0]],matrix[v[1],t[1]]] ^ M[matrix[v[1],t[0]],matrix[v[0],t[1]]]
            d = mul4(matrix,inverse)[0,0]
            inverse = M[bar[d],inverse]
        assert np.array_equal(mul4(matrix,inverse),I)
        cols = labels[move(inverse)]
        for y in U:
            hist = np.bincount(cols[y],minlength=len(A))[free]*(N//len(y))
            total = int(hist.sum())
            rows.append((total,total-int(hist.max()),int((hist>0).sum()),int(hist.max())))
    stats = [min(c) if j<3 else max(c) for j,c in enumerate(zip(*rows))]
    return dict(counts=stats,orbit_pairs=len(rows))

# F9 = F3[i] with i^2 = -1. A value a+bi is represented by a+3b.
def f9add(x,y):
    return (x%3+y%3)%3+3*((x//3+y//3)%3)


def f9mul(x,y):
    b,a = divmod(x,3)
    d,c = divmod(y,3)
    return (a*c-b*d)%3+3*((b*c+a*d)%3)


S9 = np.array([[f9add(x,y) for y in range(9)] for x in range(9)],dtype=np.int16)
P9 = np.array([[f9mul(x,y) for y in range(9)] for x in range(9)],dtype=np.int16)
C9 = np.array([(x%3)+3*(-(x//3)%3) for x in range(9)],dtype=np.int16)
I9 = np.array([0]+[list(row).index(1) for row in P9[1:]],dtype=np.int16)
roots = [1,2,3,6]
assert np.array_equal(P9[C9,np.arange(9)],np.array([0,1,1,1,2,2,1,2,2]))


def mat(a,b,field=9):
    if field == 3:
        return (a@b)%3
    u,v = a%3,a//3
    x,y = b%3,b//3
    return (u@x-v@y)%3+3*((u@y+v@x)%3)


def normalized(a):
    idx = np.argmax(a!=0,axis=-1)
    v = np.take_along_axis(a,idx[...,None],axis=-1)
    return P9[a,I9[v]]


def pack(a,field=9):
    return a@(field**np.arange(a.shape[-1],dtype=np.int64))


def iso_points(n):
    v = np.array([x for x in product(range(9),repeat=n) if
                  next((a for a in x if a),0) == 1],dtype=np.int16)
    keep = P9[v,C9[v]].sum(axis=1)%3 == 0
    return v[keep]


def u3():
    # The 224 nonzero isotropic vectors are SU_3(3)/P_3.
    X = P9[np.arange(1,9)[:,None,None],iso_points(3)].reshape(-1,3)
    assert len(X) == 224
    ind = {int(w):j for j,w in enumerate(pack(X))}
    maps = []
    for a,b,c in product(roots,repeat=3):
        k = f9mul(a,f9mul(b,c))
        for order,sgn in [([0,1,2],1),([1,0,2],2)]:
            z = P9[f9mul(k,sgn),P9[[a,b,c],X[:,order]]]
            maps.append(np.array([ind[int(i)] for i in pack(z)]))
    maps = np.unique(maps,axis=0)
    assert len(maps) == 32
    orb,_ = components(maps,len(X))
    rows = []
    for o in orb:
        colors = mat(C9[X[o[0]]],X.T)
        for j in orb:
            t = np.bincount(colors[j],minlength=9)[1:]*(32//len(j))
            total = int(t.sum())
            rows.append((total,total-int(t.max()),int((t>0).sum()),int(t.max())))
    stats = [min(c) if j<3 else max(c) for j,c in enumerate(zip(*rows))]
    return dict(counts=stats,orbit_pairs=len(rows))


def det(a,field):
    n = a.shape[-1]
    out = np.zeros(a.shape[:-2],dtype=np.int16)
    for perm in permutations(range(n)):
        parity = sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])%2
        term = 1+parity
        for j,k in enumerate(perm):
            term = P9[term,a[...,j,k]]
        out = S9[out,term]
    assert field == 9 or np.all(out<3)
    return out


def linv(a):
    n = a.shape[-1]
    d = det(a,3)
    assert np.all(d)
    ans = np.empty_like(a)
    for i,j in product(range(n),repeat=2):
        part = np.delete(np.delete(a,j,axis=-2),i,axis=-1)
        ans[...,i,j] = d*(1+(i+j)%2)*det(part,3)%3
    assert np.all(mat(a,ans,3)==np.eye(n,dtype=np.int16))
    return ans


def proj_key(A,t):
    arr = normalized(A.reshape(A.shape[:-2]+(-1,)))
    return pack(arr,t)


def sylows(n,t):
    # Matrices act on columns. Store one representative of each projective element.
    basis = np.eye(n,dtype=np.int16)
    if t == 3:
        block = []
        for a,b,e in product(range(3),range(3),[1,2]):
            if a or b:
                block.append([[a,-e*b],[b,e*a]])
        block = np.array(block,dtype=np.int16)%3
        mats = []
        for x in block:
            for y in (block if n == 4 else [[[1]],[[2]]]):
                z = np.zeros((n,n),dtype=np.int16)
                z[:2,:2] = x
                z[2:,2:] = y
                mats.append(z)
                if n == 4:
                    mats.append(z[[2,3,0,1],:])
        mats = np.array(mats)
    else:
        assert n == 4
        perms = [p for p in permutations(range(4)) if p[0]//2 == p[1]//2]
        mats = np.array([P9[basis[list(p)],np.array(z,dtype=np.int16)]
                         for p in perms for z in product(roots,repeat=4)])
        assert np.all(mat(mats,C9[mats].transpose(0,2,1))==basis)
    assert np.all(det(mats,t))
    _,inds = np.unique(proj_key(mats,t),return_index=True)
    Y = mats[inds]
    one = mats[det(mats,t)==1]
    _,inds = np.unique(proj_key(one,t),return_index=True)
    U = one[inds]
    assert (len(Y),len(U)) == {(3,3):(16,16),(4,3):(256,128),(4,9):(512,128)}[n,t]
    return Y,U


def trial_matrices(n,t):
    # Test choices only until sufficiently many witnesses have been found.
    I = np.eye(n,dtype=np.int16)
    if n == 3:
        data = np.array(list(product(range(3),repeat=9)),dtype=np.int16).reshape(-1,3,3)
        yield from data[det(data,3)==1]
    elif t == 3:
        lower = list(zip(*np.tril_indices(4,-1)))
        mats = []
        for z in product(range(3),repeat=6):
            M0 = I.copy()
            for (i,j),v in zip(lower,z):
                M0[i,j] = v
            mats.append(M0)
        for i in range(1,3000):
            yield mat(mats[(31*i)%729],mats[(53*i+i*i)%729].T,3)
    else:
        trans = [S9[I,P9[3,P9[v[:,None],C9[v]]]] for v in iso_points(4)]
        for i in range(1,3000):
            a = mat(trans[(3*i)%280],trans[(79*i+7)%280])
            yield mat(a,trans[(i*i+3)%280])


def free2(n,t):
    Y,U = sylows(n,t)
    twice = 2*len(Y)
    ys = set(map(int,proj_key(Y,t)))
    assert len(ys) == len(Y)
    hits = []
    for z in trial_matrices(n,t):
        graph = linv(z).T if t == 3 else C9[z]
        # Disjointness at 2 and pairwise inequivalence under the full Sylow.
        right = set(map(int,proj_key(mat(z,Y,t),t)))
        left1 = set(map(int,proj_key(mat(Y,z,t),t)))
        if len(right&left1) != 1:
            continue
        left2 = set(map(int,proj_key(mat(Y,graph,t),t)))
        if right&left2:
            continue
        assert len(left1|left2) == twice
        if any((left1|left2)&obj[1] for obj in hits):
            continue
        assert det(z,t)==1
        if t == 9:
            assert np.array_equal(mat(z,C9[z.T]),np.eye(n,dtype=np.int16))
        hits.append((z,right))
        if len(hits) == (7 if n == 3 else 3):
            break
    assert len(hits) == (7 if n == 3 else 3)
    return U,[z for z,_ in hits]

# In characteristic 3 compare counts in full 2-cells using relative flags.
I4,J4 = np.triu_indices(4,1)


def wedge(v,w):
    return S9[P9[v[...,I4],w[...,J4]],P9[2,P9[v[...,J4],w[...,I4]]]]


def flag_space(n,t):
    v = iso_points(4) if t == 9 else np.array([
        x for x in product(range(3),repeat=n) if next((a for a in x if a),0)==1
    ],dtype=np.int16)
    flags = []
    if t == 9:
        assert len(v)==280
        for x in v:
            w = v[mat(C9[x],v.T)==0]
            b = wedge(x,w)
            inds = np.unique(pack(normalized(b)),return_index=True)[1][1:]
            assert len(inds)==4
            flags.extend((x,w[i],C9[x]) for i in inds)
    else:
        for h in v:
            plane = v[mat(v,h,3)==0]
            for x in plane:
                if n == 3:
                    flags.append((x,x,h))
                else:
                    b = wedge(x,plane)
                    inds = np.unique(pack(normalized(b)),return_index=True)[1][1:]
                    assert len(inds)==4
                    flags.extend((x,plane[i],h) for i in inds)
    assert len(flags)=={(3,3):52,(4,3):2080,(4,9):1120}[n,t]
    return np.array(flags,dtype=np.int16)


def act_flags(g,x,t):
    n = g.shape[-1]
    inv = linv(g) if t == 3 else C9[g].swapaxes(-1,-2)
    y = mat(x[None,:,:2],g[:,None].swapaxes(-1,-2),t)
    h = mat(x[None,:,2:],inv[:,None],t)
    assert y.shape==(len(g),len(x),2,n)
    return np.concatenate([y,h],axis=-2)


def flags_key(x,t):
    n = x.shape[-1]
    a = pack(normalized(x[...,0,:]),t)
    b = pack(normalized(x[...,2,:]),t)
    if n == 3:
        return a+t**n*b
    c = pack(normalized(wedge(x[...,0,:],x[...,1,:])),t)
    return a+t**n*(b+t**n*c)


def flag_counts(n,t,U,ys):
    X = flag_space(n,t)
    ids = flags_key(X,t)
    seq = np.argsort(ids)
    assert np.all(np.diff(ids[seq])>0)
    moved = act_flags(U,X,t)
    keys = flags_key(moved,t)
    action = seq[np.searchsorted(ids[seq],keys)]
    assert np.array_equal(ids[action],keys)
    orbs,_ = components(action,len(X))
    k = len(orbs)
    assert k == {(3,3):7,(4,3):29,(4,9):21}[n,t]
    step = len(U)
    x = moved[:,[o[0] for o in orbs]].swapaxes(0,1).reshape(k*step,3,n)
    v,h = x[:,0],x[:,2]
    if n == 4:
        b = wedge(v,x[:,1])
    rows = []
    for z in ys:
        y = act_flags(z[None],x,t)[0]
        w = y[:,0]
        if n == 4:
            d = wedge(w,y[:,1])
        hist = []
        for start in range(0,len(x),step):
            idx = slice(start,start+step)
            # Vectors are stored as rows. For linear groups also keep the
            # covector defining the hyperplane.
            a0 = mat(h[idx],w.T,t)
            if t == 9:
                b0 = mat(C9[b[idx]],d.T,t)
                inv = I9[P9[a0,a0]]
                r,s = P9[a0,C9[a0]],P9[b0,inv]
            else:
                c0 = mat(v[idx],y[:,2].T,t)
                if n == 3:
                    r,s = a0,c0
                else:
                    signs = np.array([1,2,1,1,2,1],dtype=np.int16)
                    r,s = a0*c0%3,mat(b[idx]*signs,d[:,::-1].T,t)
            good = (r!=0)&(s!=0)
            labels = np.where(good,t*r+s,0)
            assert labels.max()<t*t
            counts = labels.T.reshape(k,-1)+np.arange(k,dtype=np.int64)[:,None]*t*t
            totals = np.bincount(counts.ravel(),minlength=k*t*t).reshape(k,t*t)
            assert np.all(totals.sum(axis=1)==step**2)
            assert np.all((totals[:,1:]>0).sum(axis=1)<=4)
            hist.append(totals[:,1:])
        hist = np.array(hist)
        total,mx = hist.sum(axis=2),hist.max(axis=2)
        rows.append([total,total-mx,mx])
    mat0 = np.array(rows)
    stats = [int((mat0[:,1]>=40).sum(axis=0).min()),int(mat0[:,0].min()),
             int(mat0[:,1].min()),int(mat0[:,2].max())]
    return [k,len(ys)]+stats


def thirteen(U,ys):
    # Work directly on all 5616 matrices with determinant 1, centre trivial.
    X = np.array(list(trial_matrices(3,3)))
    assert len(X)==5616
    words = pack(X.reshape(-1,9),3)
    assert len(np.unique(words))==len(X)
    index = np.full(3**9,-1,dtype=np.int32)
    index[words] = np.arange(len(X))
    def id_of(g):
        out = index[pack(g.reshape(-1,9),3)]
        assert np.all(out>=0)
        return out
    C = np.array([[0,0,1],[1,0,1],[0,1,0]],dtype=np.int16)
    assert det(C,3)==1 and not np.array_equal(np.eye(3,dtype=np.int16),C)
    M0 = C
    for _ in range(12):
        M0 = mat(M0,C,3)
    assert np.array_equal(np.eye(3,dtype=np.int16),M0)
    orbs,labels = components([id_of(mat(C,X,3)),id_of(mat(X,C,3))],len(X))
    assert Counter(map(len,orbs))=={13:3,169:33}
    N = X[np.concatenate([o for o in orbs if len(o)==13])]
    regular = np.array([len(o)==169 for o in orbs])
    comps,_ = components([id_of(mat(g,X,3)) for g in N]+
                         [id_of(mat(X,g,3)) for g in U],len(X))
    assert len(comps)==9
    g = X[[o[0] for o in comps]]
    inv = linv(g)
    left = mat(g[:,None],U,3)
    right = mat(U,inv[:,None],3)
    stats = []
    for z in ys:
        hit = mat(mat(left,z,3)[:,None,:,None],right[None,:,None],3)
        inds = labels[id_of(hit)].reshape(81,len(U)**2)
        for row in inds:
            vals = np.bincount(row,minlength=len(orbs))[regular]
            total = int(vals.sum())
            stats.append([total,total-int(vals.max()),int(vals.max())])
    return [len(comps),len(ys),min(x[0] for x in stats),min(x[1] for x in stats),
            max(x[2] for x in stats)]


def run():
    out = {"U33":u3()}
    for n in range(3,7):
        out[("L34" if n==3 else f"U{n}2")] = frames(n)
    for n,t,key in [(3,3,"L33"),(4,3,"L43"),(4,9,"U43")]:
        U,ys = free2(n,t)
        out[key] = dict(three=flag_counts(n,t,U,ys),
                        cells=np.array(ys).reshape(len(ys),-1).tolist())
        if n == 3:
            out[key]["thirteen"] = thirteen(U,ys)
    assert out["U33"]["counts"]==[24,21,6,9]
    assert out["U42"]["counts"]==[18,9,2,21]
    assert out["L34"]["counts"]==[48,39,6,9]
    assert out["L33"]["three"][2]>=3
    check = out["L33"]["thirteen"]
    assert check[2]>=250 and check[-1]<=21
    for key,B,C in [("L43",4608,3456),("U43",8000,6000)]:
        check = out[key]["three"]
        assert check[3]>=B and check[4]>=C
    Path("type_a_local.json").write_text(json.dumps(out,sort_keys=True,indent=1)+"\n")
    for key in sorted(out):
        print(key,{k:v for k,v in out[key].items() if k!="cells"})


if __name__ == "__main__":
    run()
