"""Count the sizes that survive the elementary range restrictions.
These are not counts of failed matchings or of vanishing middle coefficients.
"""
from diagonal5 import primes
from collections import Counter

def ranges():
    # For a possible remaining prime, N<2^22, n>=65537, gap>=6145,
    # N<5n/2, 200(N-n+1)>9N. Endpoints checked by substitution.
    counts=Counter()
    pairs=Counter()
    terms=Counter()
    last=None
    for p in primes(2**22):
        N=p-1
        n0=max(65537,2*N//5+1)
        n1=min(N-6145,(191*N+199)//200)
        def inside(n):
            return n>=65537 and 2*N<5*n and N-n>=6145 and 200*(N-n+1)>9*N
        if n0>n1:
            assert N<65537+6145
            continue
        assert inside(n0) and inside(n1) and not inside(n0-1) and not inside(n1+1)
        j=N.bit_length()-1
        counts[j]+=1
        pairs[j]+=n1-n0+1
        terms[j]+=n1//2+1
        last=(n1,p)
    for j in sorted(counts):print("band",j,counts[j],pairs[j],terms[j])
    print("PASS size restrictions only: primes",sum(counts.values()),"pairs",sum(pairs.values()),"series terms",sum(terms.values()),"maximum n and p",*last)
    from math import isqrt
    for x in range(last[1]+8,2**22+1,8):
        assert any(x%w==0 for w in range(2,isqrt(x)+1))
    return last

if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    ranges()

