"""Exact small-rank and tail checks for Sections 10 and 11 of solution.md."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import prod
from linear import T, primes


def unitary(n, q):
    exceptional = {(2,3),(2,5),(2,9),(3,3),(5,3)}
    return sum((F(2,2*j+1) for j in range(n//2+1,n+1)
                if j % 2 and (q,j) not in exceptional),F(0))


def symplectic(n, binary):
    # Primitive part at exponent 2aj of p, q=p^a. Drop the binary exceptions.
    return sum(((1-F(3,4*j+2))/(2*j) for j in range(n//2+1,n+1)
                if not binary or j not in (3,4,5,6,9,10)), F(0))


def odd_extension(n,b,unitary_case):
    # For Sp skip j=6 and, if b=n, the positive j=n-1 term (skip both signs).
    return sum((F(2,2*j+1) if j%2 else F(1,j+1)) *
               (F(1,2) if not unitary_case and b==3 and 3*j<=2*n else 1)
               for j in range(n//2+1,n+1) if j%b
               and (unitary_case or (j!=6 and not (b==n and j==n-1))))


def quadratic_extension(n):
    lengths = range(3,n+1,2)
    first = sum(F(1,2*j+1) * prod(1-F(1,2*i*j) for i in range(1,n//j))
                for j in lengths)
    second = sum(F(1,4*i*j) for i in lengths for j in lengths
                 if i<j and i+j<=n and j%i)
    return first-second


def main():
    for q in [2,3,5,4]:
        bad = [n for n in range(4,64) if unitary(n,q) < T]
        print("unitary exceptions",q,bad)
        assert bad == {2:[4,5,6,7,8,9,10,11,12,14,15,16],
                       3:[4,5,6,10,14], 5:[4,5,6,10,14], 4:[6,10,14]}[q]
    for is_u in (True,False):
        ext = [(odd_extension(n,b,is_u),n,b) for n in range(6 if is_u else 9,64 if is_u else 256)
               for b in primes(n-1 if is_u else n) if b>2 and n%b==0]
        print("odd extension", "U" if is_u else "Sp", min(ext))
        assert min(ext)[0] > T
    # Asymptotic odd extension, with extra loss of 1/(n-1).
    assert F(2,3)*F(69,100)-F(4,64)-F(1,63) > T
    assert F(2,3)*F(69,100)-F(1,6)-F(9,2*256) > T
    for binary in (False,True):
        start = 19 if binary else 9
        low = min((symplectic(n,binary),n) for n in range(start,64))
        print("negative cycles binary",binary,"min",low)
        assert low[0]>T
    assert (F(69,100)-F(1,64))*(1-F(3,2*64))/2 > T
    v,n = min((quadratic_extension(n),n) for n in range(9,128))
    print("quadratic extension min",v,n)
    assert v>T
    lo = F(179,400)-F(3,128)
    hi = F(180,400)+F(3,128)
    c = 1-(sum(F(1,i) for i in range(1,6))+F(1,2))*F(6,128)
    assert hi < c and lo*c-lo**2/2 > T
    print("quadratic extension tail", lo*c-lo**2/2)
    # Avoidance of eigenvalue 1 and orthogonal sign bias.
    p1,p2,p3 = (F(2**j,4**j-1) for j in (1,2,3))
    cubic = 1-p1+(p1*p1-p2)/2-(p1**3-3*p1*p2+2*p3)/6
    assert cubic > F(419,1000)
    bias = F(1,3**4*24)
    binary = (1+F(1,4)+F(1,8))*(cubic-bias)/2
    other = (1-F(4,15)-bias)/2
    assert min(binary,other) > T
    print("orthogonal sign bounds", binary, other)


if __name__=="__main__":
    main()
