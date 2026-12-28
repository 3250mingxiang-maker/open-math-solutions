"""Forced short mixed relations when there are only two active labels per cut.

Check all possible partner slots, both cut orientations and all relevant
cardinalities. The cycle-space proof is in solution.md.
"""
if not __debug__: raise RuntimeError('assertions required')
from rank6 import catalog
from itertools import product,combinations


def slots(E,F):
    # E is a pair of middle edges in rows of A. Each endpoint of F
    # specifies the middle letter used at the corresponding last entry.
    def options(M,N):
        return [{2*j+h for j,pair in enumerate(N) for h,b in enumerate(pair)
                 if b not in S} for S in M]
    act=options(E,F)
    avail=options(F,E)
    assert all(len(x)>=2 for x in act+avail)
    common=len(act[0]&act[1])
    # For each blocked slot on F[j], changing to the other lift of
    # the E-mark necessarily gives an unmarked suffix cell.
    marked={(b,2*j+h) for j,pair in enumerate(F) for h,b in enumerate(pair)}
    for j,edge in enumerate(F):
        for x in set(range(4))-avail[j]:
            b=E[x//2][x%2]
            col=2*j+edge.index(b)
            assert (b,col) in marked and (E[x//2][1-x%2],col) not in marked
    return common,avail

def cover():
    marks=catalog()
    cases=[]
    for i in (4,5,11,12,13,14,15):
        for rev in range(2):
            E,F=marks[i][::(-1 if rev else 1)]
            common,avail=slots(E,F)
            if common>1: continue
            cases.append((i,rev))
            regular=i!=12
            assert list(map(len,avail))==([2,2] if regular else [2,3])
            # Allow all choices of two or more partners, with repeats in
            # the binary grids otherwise unrestricted.
            choices=[[set(t) for k in range(2,len(a)+1) for t in combinations(a,k)] for a in avail]
            for good in product(*choices):
                delete=sum(u==v for u,v in zip(good,avail))
                assert delete>=(2 if regular else 1)
                us=[sum(x//2==h for part in good for x in part) for h in range(2)]
                if regular: assert us==[2,2]
                for n in range(7,15):
                    max_cross=n-delete-1
                    # n = size of the distinct suffix set. Each binary
                    # intersection accounts for two non-singleton slots.
                    mins=[min(e for e in range(n) if 2*n-2*e-u<=max_cross) for u in us]
                    if regular: assert mins==[n//2+1]*2
                    assert sum(mins)>=n
                    if regular: assert sum(mins)>=n+(1 if n%2 else 2)
    assert cases==[(11,0),(11,1),(12,1),(14,0),(14,1),(15,0),(15,1)]
    # Cycle combinations in dimensions two and three. A missing nonzero
    # signature in dimension three lets us use just four combinations.
    def dot(x,y):return (x&y).bit_count()%2
    for u in range(1,4):assert sum(dot(x,u) for x in range(1,4))==2
    for a in range(1,8):
        chosen=[x for x in range(1,8) if dot(x,a)]
        assert len(chosen)==4
        assert all(sum(dot(x,u) for x in chosen)==2 for u in range(1,8) if u!=a)
    for n in range(7,15):
        assert (2*(n+1)//3 if n%2 else (n+2)//2)<=9
        assert (n+1)//2<=7 and 2*n//3<=9
    return cases

if __name__=='__main__':
    print('PASS crossing and short-cycle bounds',cover())
