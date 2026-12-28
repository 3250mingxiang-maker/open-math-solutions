"""Recompute the Round 7 branch cover using signed tuples and no SAT code.

The two functions return the actual representative words. Importing this file
does not load the formula builders. In particular the six degenerate equations
are recognized here by comparing the middle letters themselves.
"""
if not __debug__: raise RuntimeError('assertions required')
from collections import Counter, defaultdict
from itertools import product, combinations
from rank6 import B, inverse as inv, reduce_word as red, identity as eq, pivot

E = ((), (-1,))
P = {red(e+b) for e,b in product(E,B)}
Q = {j:((),(-j,)) for j in [2,3]}
R = {j:{red(b+f) for b,f in product(B,Q[j])} for j in Q}
bad = {eq(a+inv(b)) for a,b in combinations(B,2)}
def encode(w): return bytes(ord('f')+x for x in w)

def local(j):
    lifts = defaultdict(list)
    for i,b,k in product(range(2),range(4),range(2)):
        lifts[red(E[i]+B[b]+Q[j][k])].append((i,b,k))
    assert Counter(map(len,lifts.values()))=={1:9,2:2,3:1}
    assert lifts[()]==[(0,0,0),(0,j,1),(1,1,0)]
    assert lifts[(-1,)]==[(1,0,0),(1,j,1)]
    assert lifts[(-j,)]==[(0,0,1),(1,1,1)]
    pairs = list(combinations(lifts,2))
    square = [p for p in pairs if not pivot(eq(p[0]+inv(p[1])))]
    assert len(pairs)==66 and len(square)==1
    assert set(square[0])=={(1,-j),(-1,j)}
    assert {lifts[w][0][0] for w in square[0]}=={0,1}
    assert {lifts[w][0][2] for w in square[0]}=={0,1}
    words = {eq(v+inv(w)) for v,w in pairs}
    assert len(words)==26 and len(bad)==6 and bad < words
    inner = words - bad - {eq((1,1,-j,-j))}
    assert len(inner)==19 and all(map(pivot,inner))
    return inner,{w:l[0][0] for w,l in lifts.items() if len(l)==1}

def cover():
    def swap(w):
        return tuple({2:3,3:2,-2:-3,-3:-2}.get(i,i) for i in w)
    def reflect(w):
        return tuple({1:2,2:1,-1:-2,-2:-1}.get(i,i) for i in reversed(w))
    assert len(P)==7 and all(len(q)==7 for q in R.values())
    H,M = local(2)
    J,N = local(3)
    assert {eq(swap(w)) for w in H}==J and len(H|J)==31
    assert {eq(reflect(w)) for w in H}==H
    # A cross in the first binary grid, with neither marked label lifted again.
    X = {red(s+inv(t)) for s,t in product(P,repeat=2)}
    X = {w for w in X if w not in P and inv(w) not in P and
         red(w+(1,))!=red((1,)+w)}
    assert len(X)==24 and set(map(inv,X))==X==set(map(swap,X))
    assert all(len(set(E)|{red(w+e) for e in E})==4 for w in X)
    # For index 0 reversal and inversion turn every column contact into a row contact.
    Z = {red(inv(t)+s) for t,s in product(R[2],repeat=2)}
    Z = {v for v in Z if v not in R[2] and inv(v) not in R[2] and
         red(v+(2,))!=red((2,)+v)}
    assert set(map(reflect,Z))==X
    # For index 1 use right translation to exchange the two column pairs.
    Y = {red(inv(t)+s) for s,t in product(R[2],R[3])}
    Y = {v for v in Y if v not in R[2] and inv(v) not in R[3]}
    assert len(Y)==27 and {inv(swap(v)) for v in Y}==Y
    assert all(len(set(Q[2])|{red(f+v) for f in Q[3]})==4 for v in Y)
    both = [(a,b) for a,b in product(M,N) if M[a]!=N[b]]
    link = [{red(inv(b)+a) for a,b in both if M[a]==t} for t in range(2)]
    assert len(both)==len(link[0]|link[1])==40 and len(link[0])==20
    assert {inv(swap(w)) for w in link[0]}==link[1]
    I0 = sorted({min(w,eq(reflect(w))) for w in H})
    X0 = sorted({min(w,inv(w)) for w in X})
    X1 = sorted({min(w,inv(w),swap(w),inv(swap(w))) for w in X})
    Y1 = sorted({min(w,inv(swap(w))) for w in Y})
    assert list(map(len,[I0,X0,H,X1,Y1,link[0]]))==[12,12,19,7,15,20]
    def cells(mode,words):return [(mode,encode(w)) for w in sorted(words)]
    return (cells('inner',I0)+cells('row',X0)+[('square',encode(eq((1,1,-2,-2))))],
            cells('inner',H)+cells('row',X1)+cells('col',Y1)+cells('link',link[0]))

if __name__=='__main__':
    for i,cases in enumerate(cover()):
        print('PASS',i,dict(Counter(mode for mode,w in cases)))
