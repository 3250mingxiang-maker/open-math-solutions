"""Finite checks for the irreducible PSL argument. See §9 of solution.md."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import gcd, isqrt

T = F(89,325)


def primes(n):
    return [p for p in range(2,n+1) if all(p % i for i in range(2,isqrt(p)+1))]


def odd(n):
    return sum((F(2,2*j+1) for j in range(n//2+1,n+1) if j>=5 and j%2),F(0))


def extension(n,b):
    z = sum((F(1,j+1) if j%2==0 else F(2,2*j+1))
            for j in range(n//2+1,n+1) if j%b and j!=6)
    if b==2 and n%4==2:
        j=n//2
        z += F(j-1,j)*F(2,2*j+1)
    return z


def phi(n):
    return sum(gcd(i,n)==1 for i in range(1,n+1))


def main():
    ext = [(extension(n,b),n,b) for n in range(4,64) for b in primes(n-1) if n%b==0]
    assert min(ext)[0] > T
    print("extension field n<64",len(ext),"min",min(ext))
    bad = [n for n in range(4,64) if odd(n) < T]
    assert bad == [4,5,6,10,14]
    print("odd lengths needing supplements",bad)
    for n,j in [(5,4),(6,4),(10,8),(14,14)]:
        assert odd(n) + (1-F(3,2*(j+1)))/j > T
    other = {
        "4,4": F(16,17*4) + F(phi(63),63*3),
        "5,2": F(30,31*5) + F(6,7*3),
        "6,2_7": F(30,31*5) + F(6,7*3)*F(2,3),
        "6,2_5": F(30,31*5) + F(4,5*4),
        "6,3": F(110,121*5) + F(2*phi(91),182*6),
        "10,2": F(126,127*7)+F(72,73*9)+F(phi(1023),1023*10)
    }
    assert min(other.values()) > T
    print("small exceptional bounds",other)
    # Conservative upper estimates on Aut(H0) for cross-characteristic
    # linear rows of Burness--Wang Table 1, except L4(2), L4(3), L4(7).
    rows = [(24,2,276595200), (16,3,479001600), (12,7,10**12), (11,2,245000000),
            (10,3,190080), (10,2,887040), (6,7,10**8), (6,13,10**8),
            (6,3,190080), (5,3,7920), (5,7,51840), (4,13,51840)]
    for n,q,u in rows:
        assert 4*gcd(n,q-1)*u < q**(n*(n-1)//2), (n,q,u)
    print("cross-characteristic size comparisons", len(rows))
    # The generic estimates at the smallest ranks used in the text.
    assert F(69,200) - F(7,2*64) > T
    assert F(2,3)*F(69,100)-F(4,64) > T
    assert F(2,7) > T


if __name__ == "__main__":
    main()
