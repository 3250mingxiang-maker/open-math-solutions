"""The alternating-incidence test after the two-generator reduction."""
if not __debug__:raise RuntimeError('assertions required')
from itertools import product, permutations
from functools import lru_cache
from check_forks import F, relator, inv, amenable_word

def sequences(n):
    for t in product(range(3),repeat=n):
        if all(a!=b for a,b in zip(t,t[1:]+t[:1])):yield t

def canonical(t):
    return min(tuple(p[i] for i in v[k:]+v[:k]) for p in permutations(range(3))
               for v in (t,t[::-1]) for k in range(0,len(t),2))
A=(b'',bytes([F+1]),bytes([F+2]))
def word(t,a=A):return b''.join(inv(a[i]) if k%2 else a[i] for k,i in enumerate(t))

@lru_cache(None)
def excluded(a):
    return {relator(word(t,a)) for n in (4,6,8) for t in sequences(n)}
def audit():
    for n in [4,6,8]:
        seq=list(sequences(n))
        orbits={canonical(t) for t in seq}
        assert len(seq)==2**n+2
        stubborn=[]
        for t in sorted(orbits):
            r=relator(word(t))
            assert r
            if not amenable_word(r,{1,2}):stubborn.append(''.join(map(str,t)))
        print('CYCLES',n,len(seq),len(orbits),stubborn)
        if n<8:assert not stubborn
        else:
            assert stubborn==['01010212','01021012']
            assert [tuple(k-F for k in word(tuple(map(int,t)))) for t in stubborn]==[(-1,-1,-2,1,-2),(-1,-2,1,1,-2)]
    assert b'' not in excluded(A)
    print('PASS normalized forbidden relators',len(excluded(A)))
if __name__=='__main__':audit()
