"""Combinatorial checks for the rank-three restriction on binary repeats."""
from itertools import product,combinations,permutations
from collections import Counter
from rank6 import B,identity,inverse,reduce_word

def check():
    V=tuple(range(4))
    edges=list(combinations(V,2))
    matching={(0,1),(2,3)}
    def tri(S):
        return len(set().union(*S))==3
    def match(U,W):
        return all(tri([U[j] for j in J])==tri([W[j] for j in J])
                   for J in combinations(range(len(U)),3))
    # A connected set of three edges on four vertices is a spanning tree.
    induced={tuple(tuple(sorted((p[i],p[j]))) for i,j in edges) for p in permutations(V)}
    assert {q for q in permutations(edges) if match(edges,q)}==induced and len(induced)==24
    for S in combinations(edges,5):
        T=[set(q) for q in combinations(S,3) if tri(q)]
        assert len(T)==2
        e,=T[0]&T[1]
        if matching<=set(S):assert e not in matching
    # Traverse three row differences. For a middle triangle, check
    # cancellations and multiply the three remaining differences.
    def diff(i,j):return reduce_word(B[i]+inverse(B[j]))
    cases=Counter()
    for signs in product([0,1],repeat=3):
        if any(a==b==1 for a,b in zip(signs,signs[1:]+signs[:1])):continue
        if any(signs):
            k=signs.index(1)
            signs=signs[k:]+signs[:k]
        vals=[diff(i,j) if s else diff(j,i) for (i,j),s in zip(((0,1),(1,2),(2,0)),signs)]
        q=identity(sum(vals,()))
        want=identity((1,2,-1,-2) if 1 not in signs else (-1,2,-1,-2))
        assert q==want
        cases[sum(signs)]+=1
    assert cases=={0:1,1:3}
    # Oriented edge i,j encodes a_i b_k = a_j b_l. No shared cell.
    options=[]
    for signs in product([0,1],repeat=6):
        cells=[(r,c) for e,s in zip(edges,signs) for r,c in zip(e,e if s else e[::-1])]
        if len(set(cells))!=12:continue
        pos=[e for e,s in zip(edges,signs) if s]
        assert all(not set(e)&set(f) for e,f in combinations(pos,2))
        options.append(len(pos))
    assert Counter(options)=={0:1,1:6,2:3}
    return len(induced),dict(Counter(options)),dict(cases)
if __name__=='__main__':print('PASS edge maps, orientations and triangles',check())

