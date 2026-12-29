"""Direct permutation tests and independent character checks for half.md.
Run with assertions enabled. All permutations are maps on zero-based letters.
"""
from random import Random
from check_gluing import mul, swap, type_of
from explore import invert, conjugate
from involution_tiles import cycles, standard, permutation
from class_math import parts
from bounded_support import missing


def turn(x, y, h, j):
    # Left multiply both factors by an image swap.
    t = swap(len(x), h, j)
    x[:] = mul(t, x)
    y[:] = mul(t, y)


def containing(x, v):
    return next(set(q) for q in cycles(x) if v in q)


def long_pair(sizes, soft, crossing=True):
    # s[0],s[1] are the two distinguished cycle lengths.
    d = list(sizes)
    if soft is not None:
        d[soft] -= 1
    groups = standard(d)
    c = permutation(groups)
    x, y = c.copy(), mul(c, c)
    ev = [i for i, k in enumerate(d) if not k % 2]
    assert not len(ev) % 2
    for i, j in zip(ev[::2], ev[1::2]):
        a, b = groups[i][:2]
        u, v = groups[j][:2]
        turn(x, y, a, u)
        turn(x, y, a, b)
        turn(x, y, v, b if a in containing(x, v) else a)
    # If the shortened distinguished cycle contains v, make it the destination.
    a = z = b0 = None
    avoid = set()
    if crossing:
        dest = 1 if soft == 1 else 0
        src = 1 - dest
        A, B = groups[src], groups[dest]
        first = containing(y, A[0])
        if B[0] not in first:
            turn(x, y, y[A[0]], B[0])
        a = next(h for h in A if y[h] in B)
        z = y[a]
        avoid.add(a)
    w = None if soft is None else groups[soft][0]
    pred = None if w is None else invert(c)[w]
    marks = []
    for g in groups:
        if len(g) >= (9 if crossing else 3):
            h = next(j for j in g if y[j] in g and y[j] != j and j not in (pred,z))
            marks.append((h, y[h]))
            avoid.add(h)
    while len(cycles(y)) > 1:
        a1, a2 = cycles(y)[:2]
        turn(x, y, y[next(h for h in a1 if h not in avoid)],
             y[next(h for h in a2 if h not in avoid)])
    assert type_of(x) == type_of(y) == [len(c)]
    assert mul(x, c) == y and (not crossing or y[a] == z)
    v = None
    if w is not None:
        v = len(c)
        t = swap(v + 1, v, w)
        x, c, y = mul(x + [v], t), mul(t, c + [v]), y + [v]
    if crossing:
        b0 = v if soft == dest else B[0]
    return x, y, c, a, z, v, b0, marks


def add_two(x, y, c, a, z):
    n = len(x)
    assert y[a] == z and a != z
    x = x + [n+1, n]
    y = list(conjugate(y + [n+1, n], swap(n+2, z, n)))
    c = mul(mul(c + [n, n+1], swap(n+2, a, n+1)), swap(n+2, z, n))
    return x, y, c


def test_mix(L, target, p, r):
    pad = L + 2*p + r - sum(target)
    assert pad == 0 or pad == 1 and r == 0
    small = [k - (p+r if i < 2 else 0) for i, k in enumerate(target)] + [1]*pad
    odd = (sum(target) - len(target)) % 2
    soft = next(i for i, v in enumerate(small) if v % 2 == 0) if odd else None
    x, y, c, a, z, v, b0, marks = long_pair(small, soft)

    def verify(length, ones, twos, demand):
        assert mul(x, c) == y
        assert type_of(x) == [length] + [2]*twos + [1]*ones
        assert type_of(y) == sorted([length-odd]+[2]*twos+[1]*(ones+odd), reverse=True)
        assert type_of(c) == sorted(demand, reverse=True)
        if v is not None:
            assert y[v] == v and c[v] != v
            assert len(containing(y, invert(c)[v])) == length-1

    verify(L-r, 0, 0, small)
    for step in range(r):
        n = len(x)
        assert y[a] == z and b0 not in containing(c, a)
        if v is not None:
            assert invert(c)[v] not in (a, b0)
        x = mul(swap(n+2, y[b0], n+1), x + [n,n+1])
        y = mul(swap(n+2, z, n), y + [n,n+1])
        c = mul(mul(c + [n,n+1], swap(n+2, b0, n+1)), swap(n+2, a, n))
        a = n
        small[0] += 1
        small[1] += 1
        verify(L-r+step+1, step+1, 0, small)
    for step in range(p):
        assert y[a] == z and z not in containing(c, a)
        n = len(x)
        x, y, c = add_two(x, y, c, a, z)
        a, z = z, n+1
        small[0] += 1
        small[1] += 1
        verify(L, r, step+1, small)
    assert tuple(small) == target+(1,)*pad
    # After all crossing steps use every reserved arrow inside one cycle.
    for j, (h, t) in enumerate(marks):
        assert y[h] == t and t in containing(c, h)
        demand = type_of(c)
        k = len(containing(c, h))
        for u in range(3):
            nn = len(x)
            demand.remove(k)
            k += 2
            demand.append(k)
            x, y, c = add_two(x, y, c, h, t)
            h, t = t, nn+1
            verify(L, r, p+3*j+u+1, demand)
    return odd, len(marks)


def short_tests():
    count = 0
    for n in range(3,31):
        for t in parts(n):
            if t[0]>4 or t[0]<3: continue
            odd = (n-len(t)) % 2
            i = next((j for j,w in enumerate(t) if w%2 == 0),None) if odd else None
            x,y,c,_,_,v,_,marks = long_pair(t,i,False)
            assert len(marks)==t.count(3)+t.count(4)
            demand = list(t)
            for j,(a,z) in enumerate(marks,1):
                k = len(containing(c,a))
                assert k in (3,4) and z in containing(c,a)
                x,y,c = add_two(x,y,c,a,z)
                demand.remove(k)
                demand.append(k+2)
                assert mul(x,c) == y
                assert type_of(c)==sorted(demand,reverse=True)
                assert type_of(x)==[n]+[2]*j
                assert type_of(y)==[n-odd]+[2]*j+[1]*odd
                if odd:
                    assert y[v]==v and len(containing(y,invert(c)[v])) == n-1
            count += 1
    x = permutation([[0,1,2],[3,4]])
    c = permutation([[0,1,3,4],[2]])
    y = mul(x,c)
    x,y,c = add_two(x,y,c,4,1)
    assert mul(x,c)==y and type_of(c)==[6,1] and type_of(y)==[2,2,2,1]
    assert y[3]==3 and c[3]!=3 and len(containing(y,invert(c)[3]))==2
    return count


def merge_test(k):
    a, b = k//20, k-4*(k//20)
    blocks = standard([4]*a+[2]*b)
    sigma = permutation(blocks[:a]+[[v] for pair in blocks[a:] for v in pair])
    x = permutation([z for i in blocks[:a] for z in (i[::2],i[1::2])]+blocks[a:])
    for j in blocks[1:]:
        h = j[0]
        sigma[0], sigma[h] = sigma[h],sigma[0]
    assert type_of(x) == [2]*(k-2*a)
    assert type_of(sigma) == [k]+[1]*b
    assert type_of(mul(x,sigma)) == [2*k-4*a]


def test_triples(k):
    j = (k+2)//3
    j += (k-j) % 2
    assert 3*j <= 2*k or k == 2
    groups = standard([3]*j)
    x = permutation(groups)
    a = (k-j)//2
    c = permutation(groups[:a] + [[i] for i in range(3*a,3*j)])
    for i in range(1,j):
        c[0], c[3*i] = c[3*i], c[0]
    assert type_of(c) == [k]+[1]*(3*j-k)
    assert type_of(mul(x,c)) == [3*j]


def test_criteria(n):
    targets = [u for m in range(3,(n-2)//2+1) for u in parts(m)
               if 1 not in u and not (m-len(u))%2]
    fails = missing(n,targets)
    retry = None
    counts = [0,0,0]
    for i, t in enumerate(parts(n)):
        f, b = t.count(1), t.count(2)
        T = n-f-2*b
        for j, u in enumerate(targets):
            m = sum(u)
            if f+b:
                if T < m: continue
                case = int(T + 2*(b-int(f == 0)) < 2*m-1)
            elif n >= 2*m+6 and (t[0] > 3 or 4 not in u):
                case = 2
            else:
                continue
            counts[case] += 1
            if fails[i] >> j & 1:
                if retry is None:
                    assert all(65521%r != 0 for r in range(2,257))
                    retry = missing(n,targets,65521)
                assert not retry[i] >> j & 1,(t,u)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions")
    counts, marks, extra = [0,0], 0, 0
    for L in range(3,23):
        for h in range(2,L+1):
            for S in range(max(h,L-h+1),L):
                for u in parts(S):
                    if u[-1] < h: continue
                    for p in range((S+h-L)//2+1):
                        sign, num = test_mix(L, u+(h,), p, S+h-L-2*p)
                        counts[sign] += 1
                        marks += num
                    if (S+h-L)%2:
                        test_mix(L,u+(h,),(S+h-L+1)//2,0)
                        extra += 1
    print("All exact-cost overflows L<=22 by sign:",*counts, "marked arrows:",marks, flush=True)
    print("Overflows with one padded letter:",extra, "short groups through 30:",short_tests(),flush=True)
    rng = Random(1912)
    count = 0
    for _ in range(3000):
        t = tuple(sorted((rng.randint(2,24) for _ in range(rng.randint(2,7))),reverse=True))
        delta = rng.randint(1,t[1]-1)
        p = rng.randint(0,delta//2)
        count += test_mix(sum(t)-delta, t, p, delta-2*p)[1]
    print("Additional 3000 groups, internal enlargements:",3*count, flush=True)
    for k in range(2,401):
        test_triples(k)
        merge_test(k)
    x = permutation(standard([3,3]))
    assert type_of(mul(invert(x), conjugate(x,swap(6,0,3)))) == [2,2,1,1]
    print("Triple and reduced two-cycle merges for k=2..400, triple product for (2,2)", flush=True)
    criteria = [test_criteria(n) for n in range(8,23)]
    print("Character checks to 22 (old overlap, new mixed, no small parts):",
          *map(sum,zip(*criteria)), flush=True)
