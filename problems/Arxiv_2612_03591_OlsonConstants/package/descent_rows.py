"""Extra interval tests used only at fixed group orders."""

if not __debug__:
    raise RuntimeError("assertions required")

from descent_fibres import table
from ctypes import c_int, POINTER
from functools import lru_cache
from math import comb, gcd

from intervals import cheap, lower_endpoint, seed as basic


def adjacent(n,h,L,g,B):
    """Use p disjoint pairs with heights taking two consecutive values."""
    D=h & -h
    surplus=2*n-h*L
    gap=L-(n+h-1)//h+1
    for p in range(min((surplus+1-D)//2,n//2,24),1,-1):
        centre=p*(L+1)
        charge=2*(p+int(g==1)+int(gcd(p,h)>1))-1+D
        for u in range(min(n-2*p,(surplus-charge)//2,24)+1):
            radius=p*((surplus-charge-2*u)//h)
            if centre-radius>=B or (u and 2*radius+1<gap):
                break
            if centre+radius+cheap(n,h)-cheap(n-u,h)>=B-1:
                B=centre-radius
                break
    return B


@lru_cache(200000)
def seed(h,L,n,g):
    B=basic(h,L,n,g,tight=True)
    if not B:
        return None
    while B>1:
        prev=B
        B=adjacent(n,h,L,g,B)
        B=lower_endpoint(B,n,h,L,g)
        if B==prev:
            break
    return B


def coefficient_cut(h,n):
    """Least k through which the middle restricted sums have been checked.

    The certificate is a uniform bound for every Fourier coefficient sum
    of the errors in the number of k-subsets with a prescribed sum.
    """
    k=n//2+1
    if n<12 or n>64 or n==h:
        return k
    p,q=(h-n)**2,n*n
    if h%2 and 8*p>h*h:
        p,q=h*h,8*n*n
    if p>=q:
        return k
    a=gcd(p,q)
    p//=a
    q//=a

    def parts(m):
        u=m//2
        # Give all powers the common denominator n*q^u.
        den=n*q**u
        values=[den*(h-1)]
        for j in range(1,u+1):
            values.append(comb(m,2*j)*comb(2*j,j)*(h-n)*p**(j-1)*q**(u+1-j))
        return den,values

    low=parts(n//2)
    high=parts((n+1)//2)
    b=24
    for a in range(b,0,-1):
        def value(m,parts):
            coeffs=parts[1]
            ans=0
            for j,c in enumerate(coeffs):
                ans+=c*(a*b)**(2*j)*(b*b+a*a)**(m-2*j)
            return ans
        u=value(n//2,low)
        v=value((n+1)//2,high) if n%2 else u
        err=u*v
        while k>2:
            j=k-1
            bound=comb(n,j)-h
            if bound<=0 or err>=low[0]*high[0]*bound**2*a**(2*j)*b**(2*(n-j)):
                break
            k=j
    return k


@lru_cache(None)
def cutoffs(h):
    a=[coefficient_cut(h,j) for j in range(h+1)]
    for row in table(h):
        a.extend(256*x+y for x,y in row)
    return (c_int*len(a))(*a)


def setup(lib):
    global test,highest,prevent
    prevent=lib.nowrap
    prevent.argtypes=6*[c_int]+3*[POINTER(c_int)]
    prevent.restype=c_int
    highest=lib.highest
    highest.argtypes=7*[c_int]+[POINTER(c_int)]+6*[c_int]+2*[POINTER(c_int)]
    highest.restype=c_int
    test=lib.occupancy
    test.argtypes=6*[c_int]+[POINTER(c_int)]
    test.restype=c_int


@lru_cache(260000)
def layers(h,L,n,g,goal):
    if h>120 or n<1 or h*L<n or L*n>2100 or L>38:
        return None
    if h==1:
        if L>n+11:
            return None
        limit=44000
    elif h==2:
        limit=9000
    else:
        limit=2000
    value=test(h,L,n,g,goal,limit,cutoffs(h))
    return value if value<=goal else None


@lru_cache(450000)
def height_cut(h,L,e,g,q,U,top,c,m,a,stop,history,low,margin):
    limit=40000 if h==1 else 5000 if L<=4 else 1800 if L<=10 else 700
    return highest(h,L,e,g,q,U,top,cutoffs(h),c,m,a,stop,limit,low,(c_int*len(history))(*history),(c_int*len(margin))(*margin))

@lru_cache(65000)
def prefix(h,L,n,g,q,room,cut):
    limit=30000 if h==1 else 6000 if h<=4 else 2000
    arr=c_int*(n+1)
    return prevent(h,L,n,g,q,limit,cutoffs(h),arr(*room),arr(*cut))==1
