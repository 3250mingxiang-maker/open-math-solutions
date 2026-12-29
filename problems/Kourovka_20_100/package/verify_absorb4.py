"""Independent checks for the constructions in Sections 19--22.
Integer linear forms, concrete vertex multisets and exact one-step probabilities.
Experiments with planted templates do not test the asymptotic probability law.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random

def edge(j,t):
    # Type j has a copy of t in part j and in the next part.
    w=[t]*3
    w[(j+2)%3]=-2*t
    return tuple(w)

def scale(w,c):
    return tuple(c*x for x in w)

def symbolic():
    # Coefficients in t,p,q,s,x,y,z,u,v,w, where p,q are fixed neighbors.
    # The last three symbols absorb arbitrary constants in the two rungs.
    def request(j,a):
        return [scale(a,c) for c in edge(j,1)]
    core=[request(0,(1,0,0,0,0,0,0,0,0,0)),
          request(0,(-1,0,0,1,0,0,0,0,0,0)),
          request(2,(-1,0,0,0,0,-1,0,0,0,0)),
          request(1,(1,0,0,-1,0,0,-1,0,0,0))]
    left=[request(1,(-1,1,0,0,0,0,0,1,0,0)),
          request(2,(1,-1,0,0,-1,0,0,-1,0,0))]
    right=[request(1,(1,0,-1,0,0,0,0,0,1,0)),
           request(2,(-1,0,1,0,0,0,0,0,-1,-1))]
    def param(j,w):
        return w[j]
    req=[param(j,e) for j,e in zip((0,0,2,1),core)]
    derivatives=[tuple(a-b for a,b in zip(u,v)) for u,v in combinations(req,2) if u[0]==v[0]]
    assert len(derivatives)==2
    # Both same-slope differences are s+y or s+z, up to sign.
    assert all(abs(d[3])==1 and d[3]==d[5]+d[6] and abs(d[5])+abs(d[6])==1
               and sum(map(abs,d))==2 for d in derivatives)
    groups=[core,left,right]
    inside=[];outside=[]
    for j,g in enumerate(groups):
        for L,R in combinations(g,2):
            for a,b in zip(L,R):
                if a[0]==b[0]:inside.append(tuple(x-y for x,y in zip(a,b)))
        for g2 in groups[:j]:
            for L,R in product(g,g2):
                for a,b in zip(L,R):
                    if a[0]==b[0]:
                        diff=tuple(x-y for x,y in zip(a,b))
                        assert 1<=max(abs(diff[1]),abs(diff[2]))<=2
                        outside.append(diff)
    want={(0,0,0,1,0,1,0,0,0,0),(0,0,0,1,0,0,1,0,0,0)}
    assert set(inside)==want and len(inside)==2,inside
    assert len(outside)*2<=120
    print('PASS affine coordinates, same-slope comparisons',len(inside),'internal,',len(outside),'cross')
    for k in range(4,502,2):
        seeds=[{i} if i%2 else {(i-1)%k,i,(i+1)%k} for i in range(k)]
        inv=[set() for _ in range(k)]
        for i,S in enumerate(seeds):
            for a in S:inv[a].add(i)
        neigh=[set().union(*(inv[a] for a in S)) for S in seeds]
        assert max(map(len,neigh))<=5
        assert all(sum(j%2 for j in A)<=2 and sum(1-j%2 for j in A)<=3 for A in neigh)
        for i in range(k):
            assert i in neigh[i] and len(seeds[i])==(1 if i%2 else 3)
    print('PASS dependency neighborhoods, even cycle lengths 4..500')

def check_instance(k,N,rng):
    def norm(T):return tuple(a%N for a in T)
    def template(j,t):return norm(edge(j,t%N))
    x,y,z=[rng.sample(range(N),k) for _ in range(3)]
    z[-1]=(z[-1]-sum(x+y+z))%N
    if z[-1] in z[:-1]:return False
    s=[0]
    for i in range(1,k):
        s.append((s[-1]+x[i]+y[i-1]+z[i-1])%N)
    bad={(u-t-s[i])%N for i in range(k) for t in [y[i],z[i]] for u in [0,N//2] if 2*u%N==0}
    assert len(bad)<=4*k
    off=next(t for t in range(N) if t not in bad)
    s=[(v+off)%N for v in s]
    assert all((s[i]-s[i-1]-x[i]-y[i-1]-z[i-1])%N==0 for i in range(k))
    a=rng.sample(range(N),k)
    c=[(s[i]-a[i])%N for i in range(k)]
    b=[(a[i-1]-a[i]+y[i-1])%N for i in range(k)]
    d=[(-x[i]-b[i])%N for i in range(k)]
    M=[];T=[];assigned=[];grouped=[]
    for i in range(k):
        for l,r,h in ((a[i],b[i],-a[i-1]-y[i-1]),(c[i],-c[i-1]-z[i-1],d[i])):
            assert (l+r+h)%N==0
            M.extend(template(j,t) for j,t in enumerate([l,r,h]))
            T.extend([norm((h,l,r)),norm((-2*r,-2*h,-2*l))])
        assigned.extend([norm((x[i],b[i],d[i])),norm((a[i],y[i],-a[i]-y[i])),
                         norm((c[i],-c[i]-z[i],z[i]))])
        grouped.extend([template(0,a[i]),template(0,c[i]),template(2,-a[i]-y[i]),
                        template(1,-c[i]-z[i])])
        if i%2==0:
            for j in (i,i+1):
                grouped.extend([template(1,b[j]),template(2,d[j])])
    assert Counter(M)==Counter(grouped)
    old=M+list(zip(x,y,z))
    new=T+assigned
    assert len(new)==len(old)==7*k and all(sum(w)%N==0 for w in M+new)
    for i in range(3):
        assert Counter(w[i] for w in new)==Counter(w[i] for w in old)
    return all(len(set(col))==len(old) for col in zip(*new))

def examples():
    rng=Random(420100)
    clean=total=0
    for N in [65536,65537,65538,65544,65550,1000000,1000003]:
        for k in (4,6,8,10,16,32,64,128):
            for _ in range(15):
                clean+=check_instance(k,N,rng)
                total+=1
    assert clean>300
    print('PASS multiset rewiring',total,'instances,',clean,'with fully disjoint vertices')

def separated():
    # Check every sign and every pair of unequal coordinates of two requested
    # templates and of a common neighbor, plus all three possible equations.
    cases=0
    for r,s,t in product(range(3),repeat=3):
        for a,b in product(range(3), repeat=2):
            if a==b:continue
            c,d=edge(r,1)[a],edge(s,1)[b]
            x,y=edge(t,1)[a],edge(t,1)[b]
            choices=[(1,1),(1,-2),(-2,1)]
            assert any(u*x==v*y for u,v in choices)
            for u,v in choices:
                for i,j in product((-1,1),repeat=2):
                    l,h=u*c,v*d
                    assert abs(l*i-h*j)<=8
                    if l*i==h*j:
                        assert i==j and l==h and l in (1,-2)
                    cases+=1
    # Independent enumeration of the neighborhoods in small cyclic groups.
    count=0
    for N in range(9,49):
        E={(i,u):tuple(a%N for a in edge(i,u)) for i in range(3) for u in range(N)}
        adj={key:{k for k,z in E.items() if any(a==b for a,b in zip(z,w))} for key,w in E.items()}
        assert all(len(a) <= 10 and max(Counter(h for h, _ in a).values()) <= 4 for a in adj.values())
        for u,v in combinations(E,2):
            if v in adj[u] or not adj[u]&adj[v]:continue
            assert any(a%N==0 for i,x in enumerate(E[u]) for j,y in enumerate(E[v])
                       if i!=j for a in (x-y,x+2*y,2*x+y))
            count+=1
    print('PASS common-neighbor equations',cases,'symbolic cases and',count,'disjoint template pairs')
    v=[Counter((0,0,2,1)),Counter((0,0,2,1,1,2,1,2))]
    assert [sum(v[i][a]*v[j][a] for a in range(3)) for i,j in [(0,0),(0,1),(1,1)]]==[6,10,22]

def step():
    # Enumerate every surviving subhypergraph of a small addition table.
    # Include dead focal vertices. Each edge carries a rational weight in (0,1].
    rng=Random(120100)
    total=0
    for N in (2,3,4):
        allV=range(3*N)
        H=[(frozenset([i,N+j,2*N+(-i-j)%N]),F(rng.randrange(1,5),4))
           for i,j in product(range(N),repeat=2)]
        h=F(1,8*N);D=F(N)
        for mask in range(1<<(3*N)):
            S={v for v in allV if mask>>v&1}
            live=[(E,w) for E,w in H if E<=S]
            choices=[(E,h*w/D) for E,w in live]
            choices.extend((frozenset([v]),h*(1-sum(w for E,w in live if v in E)/D)) for v in S)
            assert sum(p for E,p in choices)<1 and all(p>=0 for E,p in choices)
            assert all(sum(p for E,p in choices if v in E)==h for v in S)
            for v in allV:
                links=[(E-{v},w) for E,w in H if v in E and E-{v}<=S]
                deg=sum(w for _,w in links)
                loss=[(sum(w for L,w in links if L&E),p) for E,p in choices]
                assert all(0<=r<=3 for r,p in loss)
                extra=h/D*sum(w*w for E,w in live if v in E)
                assert sum(r*p for r,p in loss)==2*h*deg-extra
                assert sum(r*r*p for r,p in loss)<=6*h*deg
                total+=1
    print('PASS exact one-step means and second moments',total,'vertex/state pairs')


def ordered_cycle(N, x, y, z):
    """Construct the order in Section 21.1 and check each score, including ties."""
    k = len(x)
    assert all(len(set(L)) == k for L in (x,y,z)) and sum(x+y+z) % N == 0
    todo = x[1:]
    ordered, s = [x[0]], [0]
    def four(i, v):
        return tuple((v+a) % N for a in (0,y[i],z[i],y[i]+z[i]))
    batches = 0
    while todo:
        r = len(todo)
        counts = [Counter() for _ in range(4)]
        for j in range((r+1)//2):
            i = len(s)
            start = s[-1]+y[i-1]+z[i-1]
            scores = [sum(c[a] for c,a in zip(counts, four(i,start+u))) for u in todo]
            assert len(todo) > j and sum(scores) <= 4*j and min(scores) <= 3
            u = todo.pop(scores.index(min(scores)))
            ordered.append(u)
            s.append((start+u) % N)
            for c, a in zip(counts, four(i,s[-1])):
                c[a] += 1
                assert c[a] <= 4
        batches += 1
    assert batches <= (k-1).bit_length()
    assert sorted(ordered) == sorted(x)
    assert all((s[i]-s[i-1]-ordered[i]-y[i-1]-z[i-1]) % N == 0 for i in range(k))
    bad = {(-s[i]-v+t) % N for i in range(k) for v in (y[i], z[i])
           for t in (0,N//2) if (2*t) % N == 0}
    assert len(bad) <= 4*k < N
    off = next(t for t in range(N) if t not in bad)
    s = [(v+off) % N for v in s]
    for L in zip(*(four(i,v) for i,v in enumerate(s))):
        assert max(Counter(L).values()) <= 4*batches+1
        assert max(Counter(2*v % N for v in L).values()) <= 2*(4*batches+1)
    return ordered, s


def offset_checks():
    """Directly reparameterize each request using each possible anchor."""
    rng = Random(2026122901)
    tested = exceptions = ordinary = 0
    for k in (4,6,8,12,16,32,64,128,256):
        for N in (8*k+1, 8*k+2, 8*k+8):
            for structured in (True, False):
                if structured:
                    # Before reordering, all s_i are zero.
                    y = list(range(k))
                    z = list(range(k))
                    x = [(-y[i-1]-z[i-1]) % N for i in range(k)]
                else:
                    while True:
                        x,y,z = (rng.sample(range(N),k) for _ in range(3))
                        x[0] = (x[0]-sum(x+y+z)) % N
                        if x[0] not in x[1:]:
                            break
                x,s = ordered_cycle(N,x,y,z)
                families = []
                for i in range(k):
                    A = [(1,1,0),(1,-1,s[i]),(3,-1,-y[i]),(2,1,-s[i]-z[i])]
                    B = [(2,1,0),(3,-1,-x[i])]
                    allowed = {a % N for v in (s[i],y[i],z[i],s[i]+y[i],
                               s[i]+z[i],s[i]+y[i]+z[i],x[i]) for a in (v,-v)}
                    for group, H in ((i,A), (i-i%2,B)):
                        for anchor, (typ,a,b) in enumerate(H):
                            rest = [(j,h*a,(c-h*a*b) % N)
                                    for l,(j,h,c) in enumerate(H) if l != anchor]
                            assert all(c in allowed for _,_,c in rest)
                            assert len({(h, 2*c % N) for _,h,c in rest} | {(1,0)}) == len(H)
                            families.append((group,typ,rest))
                if k <= 16:
                    for (i,t,L),(j,u,R) in combinations(families,2):
                        if i == j or t != u:
                            continue
                        H = L+R+[(t,1,0)]
                        assert len(H) in (3,5,7)
                        overlap = {(h,2*c % N) for _,h,c in L} & {(h,2*c % N) for _,h,c in R}
                        if overlap:
                            exceptions += 1
                            continue
                        ordinary += 1
                        # Enumerate the values at which the list loses a distinct index.
                        bad = sum(len({(j,(h*v+c) % N) for j,h,c in H}) != len(H)
                                  for v in range(N))
                        assert bad <= len(H)*(len(H)-1) <= 42
                tested += 1
    assert ordinary and exceptions
    print('PASS batch orders',tested,'cycles, anchored comparisons',ordinary,'ordinary,',exceptions,'exceptional')


def exclusion_checks():
    """Check the three restrictions on t directly by separating affine lists."""
    rng = Random(861207)
    cases = 0
    for N in (127,128,129,256,257,258,512):
        for _ in range(16):
            def offsets():
                while True:
                    s,y,z = (rng.randrange(N) for _ in range(3))
                    if (2*(s+y)) % N and (2*(s+z)) % N:
                        return [(1,0),(-1,s),(-1,-y),(1,-s-z)]
            A, left, right = offsets(), offsets(), offsets()
            def separate(H):
                return len({(a,2*b % N) for a,b in H}) == len(H)
            def shift(H,c):
                return [(u,u*c+v) for u,v in H]
            x,x2,p,q,y,z = (rng.randrange(N) for _ in range(6))
            fail6 = fail8 = 0
            for t in range(N):
                a = left+[(1,y-t),(-1,t-y-x)]
                b = right+[(-1,t+z),(1,-t-z-x2)]
                fail6 += not (separate(a) and separate(b))
                # With b_i and b_{i+1} fixed the two translations are t-p, t-q.
                fail8 += not (separate(left+shift(A,t-p)) and separate(right+shift(A,t-q)))
            assert fail6 <= 32 and fail8 <= 64
            cases += 1
    print('PASS six- and eight-request exclusions in',cases,'complete parameter sweeps')


def correction():
    """Check the contraction by exact integer updates with a shared denominator."""
    rng = Random(86501)
    trials = 0
    for N in (40, 41, 64, 65, 97):
        u = N - 115*N//1000
        for _ in range(6):
            P = [set(rng.sample(range(N), u)) for _ in range(3)]
            E = [(x, y, (-x-y) % N) for x in P[0] for y in P[1] if (-x-y) % N in P[2]]
            weights = [2]*len(E)
            den = 3*u-N
            last = None
            for _ in range(10):
                rem = [{x: den for x in part} for part in P]
                for e, a in zip(E, weights):
                    for j, x in enumerate(e):
                        rem[j][x] -= a
                sums = [sum(d.values()) for d in rem]
                assert len(set(sums)) == 1
                # f has denominator 3*u*den, then the edge correction divides by u.
                f = [{x: 3*u*t-2*sums[0] for x, t in d.items()} for d in rem]
                norm = F(max(abs(t) for d in rem for t in d.values()), den)
                if last is None:
                    assert norm <= F(N-u, 3*u-N)
                else:
                    assert norm <= 5*F(N-u, u)*last
                last = norm
                weights = [3*u*u*a + sum(f[j][x] for j, x in enumerate(e))
                           for a, e in zip(weights, E)]
                den *= 3*u*u
                assert min(weights) > 0 and 2*N*max(weights) < 5*den
            trials += 1
    print('PASS dense fractional corrections', trials, 'tables with 10 exact iterations each')


def palette():
    """Exercise (28) with actual unused colors and recheck every repaired matching.
    These small examples test the repair rule only, with an enlarged random palette.
    """
    rng = Random(170100)
    p, n = 1009, 400
    runs = repairs = skipped = 0
    for holes in (4, 8, 12, 16):
        for _ in range(20):
            pool = rng.sample(range(1, p), p-1)
            rows = []
            cols = list(range(1, n+1))
            rng.shuffle(cols)
            J = set(rng.sample(range(1, p), 300))
            M = []
            used = set()
            for _ in range(n-holes):
                b = cols.pop()
                blocked = used | J
                i = next(i for i, x in enumerate(pool) if x*b % p not in blocked)
                x = pool.pop(i)
                rows.append(x)
                M.append((x,b))
                used.add(x*b % p)
            rows.extend(pool[:holes])
            assert not used & J
            for r, (x0, b0) in enumerate(zip(rows[-holes:], cols)):
                fresh = J - used
                assert len(used & J) <= 4*r
                I = [(i, x0*b % p) for i, (x,b) in enumerate(M) if x0*b % p in fresh]
                L = [(j, x*b0 % p) for j, (x,b) in enumerate(M) if x*b0 % p in fresh]
                for h, (xh, bh) in enumerate(M):
                    left = [(i, a, M[i][0]*bh % p) for i, a in I
                            if i != h and M[i][0]*bh % p in fresh and M[i][0]*bh % p != a]
                    right = [(j, xh*M[j][1] % p, d) for j, d in L
                             if j != h and xh*M[j][1] % p in fresh and xh*M[j][1] % p != d]
                    if min(len(left), len(right)) >= 6:
                        break
                else:
                    raise AssertionError('No suitable middle index in planted instance')
                i, a, b = left[0]
                forbidden = [j for j, c, d in right if i == j or {a,b} & {c,d}]
                assert len(forbidden) <= 5
                skipped += len(forbidden)
                j, c, d = next(pair for pair in right if pair[0] not in forbidden)
                assert len({a,b,c,d}) == 4 and {a,b,c,d} <= fresh
                new = [(x0, M[i][1]), (M[i][0], bh), (xh, M[j][1]), (M[j][0], b0)]
                assert [x*y % p for x,y in new] == [a,b,c,d]
                M = [e for idx,e in enumerate(M) if idx not in (i,h,j)] + new
                used = {x*y % p for x,y in M}
                assert len(M) == len(used) == n-holes+r+1
                assert len({x for x,y in M}) == len({y for x,y in M}) == len(M)
                repairs += 1
            assert {x for x,y in M} == set(rows) and {y for x,y in M} == set(range(1,n+1))
            runs += 1
    print('PASS four-edge repairs', repairs, 'in', runs, 'runs, forbidden right choices', skipped)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    symbolic();separated();offset_checks();exclusion_checks();examples();step();correction();palette()
