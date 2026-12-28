"""Finite double-coset calculations for the nonabelian lifting argument."""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import product
from collections import Counter
from pathlib import Path
import json
from fractions import Fraction as F

def factors(n):
    d = {}
    h = 2
    while h*h <= n:
        while n%h == 0:
            d[h] = d.get(h,1)*h
            n //= h
        h += 1
    if n>1:
        d[n] = n
    return d


class PSL:
    def __init__(self,q):
        r, = factors(q)
        assert q in (4,5,7,8,9,16,17,25,31,49)
        self.q = q
        k = range(q)
        if q in (4,8,16):
            # Binary polynomials modulo X^d+X+1, d in {2,3,4}.
            def mul(a,b):
                z = 0
                for _ in range(q.bit_length()-1):
                    if a&1:
                        z ^= b
                    a >>= 1
                    b <<= 1
                    if b >= q:
                        b ^= q+3
                return z
            def add(a,b):
                return a^b
        elif q in (9,25,49):
            # i^2 is a nonsquare modulo r, encoding a+bi by a+rb.
            ns = next(x for x in range(2,r) if pow(x,(r-1)//2,r)==r-1)
            def mul(a,b):
                y,x = divmod(a,r)
                v,u = divmod(b,r)
                return (x*u+ns*y*v)%r + r*((x*v+y*u)%r)
            def add(a,b):
                return (a%r + b%r)%r + r*((a//r + b//r)%r)
        else:
            def mul(a,b):
                return a*b%q
            def add(a,b):
                return (a+b)%q
        A = [[add(a,b) for b in k] for a in k]
        M = [[mul(a,b) for b in k] for a in k]
        N = [row.index(0) for row in A]
        assert all(sorted(M[x])==list(k) for x in range(1,q))
        assert all(M[x][A[y][z]] == A[M[x][y]][M[x][z]] and
                   M[x][M[y][z]] == M[M[x][y]][z] for x,y,z in product(k,repeat=3))
        inverses = [0] + [row.index(1) for row in M[1:]]
        # Solve ad=1+bc. For a=0 keep all d exactly when 1+bc=0.
        elements = []
        for a,b,c in product(k,repeat=3):
            v = A[1][M[b][c]]
            for d in ([M[inverses[a]][v]] if a else k if not v else []):
                h = a,b,c,d
                if h <= tuple(N[x] for x in h):
                    assert A[M[a][d]][N[M[b][c]]] == 1
                    elements.append(h)
        self.n = len(elements)
        assert self.n == q*(q*q-1)//(1+q%2)
        self.G = range(self.n)
        ind = {h:i for i,h in enumerate(elements)}
        ind.update({tuple(N[x] for x in h):i for i,h in enumerate(elements)})
        self.elements, self.ind, self.M, self.N = elements, ind, M, N
        self.one = ind[(1,0,0,1)]
        def prod(i,j):
            a,b,c,d = elements[i]
            e,f,g,h = elements[j]
            return ind[A[M[a][e]][M[b][g]], A[M[a][f]][M[b][h]],
                       A[M[c][e]][M[d][g]], A[M[c][f]][M[d][h]]]
        self.inv = [ind[d,N[b],N[c],a] for a,b,c,d in elements]
        assert all(prod(x,self.inv[x])==prod(self.inv[x],x)==self.one for x in self.G)
        if self.n<=504:
            tables = [[prod(x,y) for y in self.G] for x in self.G]
            self.m = lambda x,y: tables[x][y]
        else:
            self.m = prod
        self.fac = factors(self.n)

    def times(self,B,C):
        return frozenset(self.m(x,y) for x in B for y in C)

    def conj(self,x,H):
        return frozenset(self.m(self.m(x,h),self.inv[x]) for h in H)

    def sylow(self,p):
        S = frozenset([self.one])
        while len(S) < self.fac[p]:
            for x in self.G:
                if x in S or self.conj(x,S)!=S:
                    continue
                y = x
                for _ in range(1,p):
                    y = self.m(y,x)
                if y in S:
                    B = [self.one]
                    for _ in range(1,p):
                        B.append(self.m(B[-1],x))
                    S = self.times(S,B)
                    break
            else:
                raise AssertionError('Sylow growth stalled')
        assert self.times(S,S)==S and len(S)==self.fac[p]
        return S

    def cells(self,L,R):
        left = set(self.G)
        out = []
        while left:
            x = min(left)
            C = self.times(self.times(L,[x]),R)
            assert C <= left
            left -= C
            if len(C) == len(L)*len(R):
                out.append(sum(1<<c for c in C))
        return out

    def parts(self,p):
        h = self.sylow(p)
        ps = sorted({self.conj(x,h) for x in self.G},key=sorted)
        ans = [self.cells(l,r) for l,r in product(ps,repeat=2)]
        assert len(set(map(len,ans)))==1
        return ans


def regular_profiles(G):
    # The terminal A5 argument only needs single-prime comparisons.
    # Keep every ordered pair of inner Sylows at two and at the odd prime.
    X = [a for cells in G.parts(2) for a in cells]
    assert len(X)==75 and all(x.bit_count()==16 for x in X)
    out={}
    for p,n,margin in [(3,100,8),(5,36,6)]:
        odd=G.parts(p)
        assert len(odd)==n
        counts=Counter()
        for a,cells in product(X,odd):
            values=sorted(((a&b).bit_count() for b in cells),reverse=True)
            counts[tuple(values)]+=1
        loss=max(16-sum(row) for row in counts)
        rest=min(sum(row)-row[0] for row in counts)
        assert loss==4 and rest==margin
        out[p]=dict(tests=len(X)*n,excluded_at_most=loss,outside_at_least=rest,
                    profiles=[[list(row),count] for row,count in sorted(counts.items())])
    return out


def lists(q,G):
    # The first pair of Sylows may be fixed by a two-sided translation.
    X = G.parts(2)[0]
    p,q1 = (5,3) if q in (4,5) else (7,3) if q==7 else (3,5)
    Y,Z = G.parts(p),G.parts(q1)
    hist = Counter()
    bad_shapes = set()
    least, least_distinct = G.n,G.n
    if q in (4,5):
        assert (len(X),len(Y[0]),len(Z[0]))==(3,2,6)
        for y,z in product(Y,Z):
            bad = 0
            for a,b in product(X,y):
                m = a&b
                counts = [(m&c).bit_count() for c in z]
                least = min(least,sum(counts))
                least_distinct = min(least_distinct,sum(x>0 for x in counts))
                if sum(counts)-max(counts)<2:
                    bad += 1
                    bad_shapes.add(tuple(sorted((n for n in counts if n),reverse=True)))
            hist[bad]+=1
        assert least>=4 and least_distinct>=2 and max(hist)<=1
        assert hist=={0:3312,1:288}
        assert bad_shapes=={(4,1)}
    else:
        # Rank each prefix by how many representatives can be retained at
        # the terminal stage. Only the first 2/3/1 required colors count.
        assert len(X)==(1 if q==7 else 4)
        # Z-good if there are at least two cells of Z with >=2 elements.
        # For each first/second-cell intersection, store its set of good Z.
        good = {}
        for y in Y:
            for a,b in product(X,y):
                m = a&b
                if m in good:
                    continue
                ok = 0
                for i,z in enumerate(Z):
                    n = 0
                    for c in z:
                        if (m&c).bit_count()>=2:
                            n += 1
                            if n==2:
                                ok |= 1<<i
                                break
                good[m] = ok
        for y in Y:
            seconds = []
            for a in X:
                once = twice = 0
                for b in y:
                    bits = good[a&b]
                    twice |= once & bits
                    once |= bits
                seconds.append(twice)
            for i in range(len(Z)):
                hist[sum((bits>>i)&1 for bits in seconds)]+=1
        assert min(hist) == len(X)
        least = least_distinct = 2
    # The stronger prescribed-cell step only needs one 2-coset at 7
    # and 9. At A5 the two nontrivial cosets inside its normalizer suffice.
    U = G.sylow(2)
    at_three, other = (Y,Z) if p==3 else (Z,Y)
    if q in (4,5):
        U = {x for x in G.G if x not in U and G.conj(x,U)==U}
    assert len(U)==8
    mask = sum(1 << x for x in U)
    usable = Counter(sum(bool(c & ok) for c in row)
                     for row in at_three for ok in (mask & sum(cells) for cells in other))
    expected = ({1:576,4:2496,5:192,6:336} if q in (4,5) else
                {2:2048,5:7936,6:5376,7:34816} if q==7 else
                {2:41504,3:1024,4:87072})
    assert usable == expected
    reverse = Counter(sum(bool(c & ok) for c in row)
                      for row in other for ok in (mask & sum(cells) for cells in at_three))
    assert reverse==({2:3600} if q in (4,5) else
                     {2:1792,3:48384} if q==7 else
                     {2:544,3:1536,4:12192,5:27136,6:67712,8:20480})
    return dict(order=[2,p,q1],regular_colors=[len(X),len(Y[0]),len(Z[0])],
                one_side_usable_3_colors=dict(sorted(usable.items())),
                one_side_usable_other_colors=dict(sorted(reverse.items())),
                left_right_families_after_normalization=len(Y)*len(Z),
                histogram_stat='bad cell pairs' if q in (4,5) else 'available first colors',
                histogram=dict(sorted(hist.items())),last_stage_elements_at_least=least,
                last_stage_colors_at_least=least_distinct)


def arithmetic(exact):
    y = F(17,10)
    z = 14/y**6
    w = 5/y**4
    tail7 = y + 2/y**5/(1-y**-2)/(1-z**6)
    tail5 = y + y/5*(w+w**5/(1-w**5)) + 2/y**9/(1-1/y)
    assert z < 1 and w < 1 and tail7<2 and tail5<2
    assert 1-F(67**2,2*64*63)-F(1,65)-F(4,63)>F(1,3)
    assert F(64*63,6*65)>F(20,3)
    rows = []
    for q in range(8,64):
        if q==9 or len(factors(q))!=1:
            continue
        r = next(iter(factors(q)))
        n = q*(q*q-1)//(1+q%2)
        D = factors(n)
        if q in exact:
            M = F(n-sum(h['excluded'] for h in exact[q].values()))
        else:
            loss = F(1,q+1)
            if r!=2:
                c = q*(q+(1 if q%4==1 else -1))//2
                loss += F((1+D[2]//2)**2,c)
            for p in D:
                if p not in (r,2):
                    loss += F(2*(p-1),q*(q-1))
            M = n*(1-loss)
        # Pick a simple rational y. Use no floating point in the inequalities.
        for j in range(10,50):
            y = F(j*q*q,10)
            assert y>=5
            bound = y + 1  # Covers every missing prime collectively.
            for p,x in D.items():
                z = p*(x*x/y)**(p-1)
                if z>=1:
                    break
                bound += y/p*(z+z**p/(1-z**p))
                if bound >= M:
                    break
            else:
                if bound < M:
                    upper = (bound*1000).__ceil__()
                    assert F(upper,1000) < M
                    rows.append(dict(q=q,n=n,available_lower=str(M),y=str(y),
                                     required_upper_thousandths=upper))
                    break
        else:
            raise AssertionError((q,M))
    return dict(mask_tail_7=str(tail7),tail_5_skip_7=str(tail5),rows=rows)


def run():
    exact = {}
    small = {}
    profiles = {}
    for q in [4,5,7,8,9,17,31]:
        G = PSL(q)
        exact[q] = {}
        for p,s in G.fac.items():
            h = G.sylow(p)
            cells = G.cells(h,h)
            nreg = len(cells)
            assert all(c.bit_count()==s*s for c in cells)
            # Check the cell-size test element by element against conjugation.
            union = sum(cells)
            direct = sum(1<<x for x in G.G if len(h & G.conj(x,h))==1)
            assert direct==union
            exact[q][p] = dict(sylow=s,regular_cells=nreg,excluded=G.n-s*s*nreg)
        print('q',q,'order',G.n,'counts',exact[q],flush=True)
        if q in (4,5):
            profiles[q] = regular_profiles(G)
            print('regular A5 profiles',q,profiles[q],flush=True)
        if q in (4,5,7,9):
            small[q] = lists(q,G)
            print('lists',q,small[q],flush=True)
    assert profiles[4]==profiles[5]
    result = arithmetic(exact)
    print('Exact rational rows',len(result['rows']),[t['q'] for t in result['rows']])
    print('Small-list tails are both strictly below two.')
    Path('psl2_cells.json').write_text(json.dumps(dict(cells=exact,lists=small,profiles=profiles,
        inequalities=result),indent=2)+'\n',encoding='utf-8')


if __name__ == '__main__':
    run()
