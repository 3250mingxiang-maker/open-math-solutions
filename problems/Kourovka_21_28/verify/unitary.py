"""Order-only certificates for residual special unitary cases."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as F
from math import gcd, prod, lcm
from explore import divisors
from linear import T,phi,odd


def su(n,q):
    return q**(n*(n-1)//2)*prod(q**j-(-1)**j for j in range(2,n+1))


def missed(n,q,M):
    # Proportion of SU whose semisimple order does not divide M.
    def probability(e):
        b=[None]
        for j in range(1,n+1):
            v=q**j-(-1)**j
            s=gcd(M,v)
            b.append(F(s,v) if (v//s)%e==0 else F(0))
        w=[F(1)]
        for k in range(1,n+1):
            w.append(sum(w[k-j]*b[j] for j in range(1,k+1))/k)
        return w[n]
    return 1-sum(phi(e)*probability(e) for e in divisors(q+1))


def small(n,q,cutoff=None):
    z=gcd(n,q+1)
    if cutoff is None:
        cutoff=q**n
    # For p'-orders it is enough to enumerate lcms of divisors of single
    # coordinate orders, including the centre. No factoring of group orders.
    A={z}
    for j in range(1,n+1):
        ds=divisors(q**j-(-1)**j)
        A={lcm(x,y) for x in A for y in ds if lcm(x,y)<z*cutoff}
    assert all(su(n,q)%x==0 for x in A)
    maxi=[x for x in sorted(A,reverse=True) if all(y%x for y in A if y>x)]
    return min((missed(n,q,x),x) for x in maxi),len(A),len(maxi)


def main():
    import atlas_scan
    _,cent,_,_=atlas_scan.read_tables()
    vals=[]
    for n in range(7,17):
        (v,x),a,m=small(n,2)
        assert v>T
        vals.append((v,n,x))
        print("U(n,2) small S",n,"lcms",a,"maximal",m,"min millionths",int(v*10**6))
    print("small S minimum",min(vals))
    assert min(vals)==(F(1537,3311),7,45)
    # Upper multiples of |Aut(socle)| via ordinary table order and
    # allowances for outer automorphisms. Extra factors are conservative.
    rows={9:[("L2(19)",2),("J3",2),("L3(4)",12)],
          10:[("U5(2)",2)],12:[("Suz",2)],
          15:[("U6(2)",6)],16:[("O10-(2)",2),("A11",2),("L4(4)",4)]}
    assert cent["L4(4)"][0]==4**6*15*63*255
    D=2*cent["O10-(2)"][0]
    assert D==1253376*2*cent["A11"][0]==12672*4*cent["L4(4)"][0]
    for n,pairs in rows.items():
        for g,outer in pairs:
            v=missed(n,2,gcd(n,3)*cent[g][0]*outer)
            assert v>T,(n,g,v)
            print("binary BW row",n,g,"lower millionths",int(v*10**6))
    for n in (6,10,14):
        j=n-2
        assert odd(n)+F(1,j+1)>T
        assert odd(n)+F(1,2*j)>T
        assert odd(n)+F(1,n)*(1-F(2,n))>T
    for t in range(1,7):
        u=91*t
        for a in divisors(7*t):
            for b in divisors(13*t):
                if a>1 and b>1 and a%13==1 and b%7==1:
                    assert 12*a+6*b>u-1
    assert F(3,13)+F(4,21)>T
    assert F(1,8)+F(4,27)+F(1,12)>T
    assert [cent["U4(3)"][j-1] for j in range(15,21)]==[8,27,27,27,27,12]
    print("exceptional unitary order checks pass")


if __name__=="__main__":
    main()
