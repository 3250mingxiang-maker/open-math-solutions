"""Integer tests for double coverage of an interval of coset heights.

Every positive result is a sufficient condition. Infinity (None) means that
there is no certificate from the attempted tests. The proof never discards
a kernel, occupancy or reserve height because of such a failure.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from math import isqrt

from growth import cap, kernel


def cheap(n, h):
    assert n >= 0
    z, r = divmod(n, h)
    return h*z*(z+1)//2+(z+1)*r


def avoid(length, a, b):
    """Bound on occupied levels if no pair has distance in [a,b]."""
    q, r = divmod(length, a+b)
    return q*a + min(r, a)


@lru_cache(maxsize=32768)
def switches(n, h, length, target):
    """Greedily find sufficient distances for a run of the target width."""
    width = 1
    pairs = 0
    while width < target:
        lo, hi = 0, width+1
        while lo+1 < hi:
            a = (lo+hi)//2
            if n-2*pairs > h*avoid(length, a, width):
                lo = a
            else:
                hi = a
        if not lo:
            return None
        assert 1 <= lo <= width and n-2*pairs > h*avoid(length, lo, width)
        pairs += 1
        width += lo
    return pairs, width


def pair_cost(r,L,width,h,tight):
    """Upper bound on the sum of lower members in r switch pairs."""
    if not tight:
        return r*L-width+1
    top = r*L+r-cheap(r,h)
    total = 2*r*L+2*r-cheap(2*r,h)
    return min(top-width+1,(total-width+1)//2)


def before(n, h, L, g, W, tight=False):
    """Grow kernel support first, then use pairs at different heights."""
    j = 0
    choices = []
    while True:
        need = h+2-g
        if n > (need-1)*L:
            match = switches(n-need, h, L, L)
            if match:
                r, width = match
                cost = pair_cost(r,L,width,h,tight)
                if need == 2 or 2*((need-1+j)*L+cost) <= W:
                    choices.append((1+j)*L+cost)
        if g == h or 2*n <= h*L:
            break
        g = 2*g-g*g//h
        n -= 2
        j += 1
    return choices


def after(n, h, L, low, width, g, W, tight=False):
    """Grow integer width first, then fill a fibre. low is the first
    available height. n counts the nonreserved positive positions."""
    length = L-low+1
    match = switches(n, h, length, width)
    if not match:
        return []
    r, w = match
    e = pair_cost(r,L,w,h,tight)
    A = n-2*r
    choices = []

    def take(b, excess):
        # Weight of the seed less its covered upper endpoint.
        if 2*(excess+e) <= W:
            choices.append(b+e)

    if h == 1 and A >= 4 and A*(A-1)//2 > 2*length-3:
        choices.append(2*L-1+e)
    if 2*A >= (length+1)*h+4:
        take(L+low, (2*h-1)*(L+low))
    if length >= 2 and 2*A > length*(h+1):
        take(2*L-1, h*L)
        if 2*A > length*(h+3):
            choices.append(2*L-1+e)
    if A > (h//2+3)*length:
        take(3*L, (h//2+1)*L)
    j = 0
    while True:
        if A-2*j > (h+2-g)*length:
            choices.append((j+1)*L+e)
        if A-2*j > (h+1-g)*length:
            take((j+1)*L, (j+h+1-g)*L)
        if g == h or 2*(A-2*j) <= length*h:
            break
        g = 2*g-g*g//h
        j += 1
    return choices


def lower_endpoint(B, n, h, L, g):
    """Extend a previously proved interval towards zero."""
    M = h*L
    count = (2*n-M-2*h-4)//2
    base = (2*n-M-4)//h-2
    if count >= 0 and cheap(count+1,h)+L >= B-1:
        B = min(B, L-base)
    gap = L-(n+h-1)//h+1
    two_torsion = h & -h
    single = two_torsion+1
    both = min(two_torsion+3, (h+2)//g+1)
    if g >= 2:
        both = min(both, single)
    for p in range(min(12,(B-1)//(L+1)), 0, -1):
        mid = p*(L+1)
        if mid >= B:
            continue
        for u in range(min(n//2,14)+1):
            radii = [(2*n-M-2*u-4*j-(both if j == p-1 else single))//h
                     for j in range(p)]
            if min(radii) < 0:
                break
            J = sum(radii)
            if u and 2*J+1 < gap:
                break
            if mid+J+cheap(n,h)-cheap(n-u,h) >= B-1:
                B = min(B, mid-J)
                break
    assert B >= 1
    return B


@lru_cache(maxsize=65536)
def seed(h, L, n, g, simple=False, tight=False):
    """At least n positive positions, and at least g kernel sums.
    A successful result is an upper bound on the lower endpoint."""
    M = L*h
    W = cheap(n,h)
    assert 0 < n <= M and W >= L and 1 <= g <= h
    mmax = min(L-1, isqrt(2*M))
    while cheap(mmax,h) >= L:
        mmax -= 1
    assert n > mmax
    if simple and 2*(n-mmax) >= M+4*h+7:
        return 2*L-1
    ans = before(n,h,L,g,W,tight) + after(n,h,L,1,L,g,W,tight)
    if 2*(n-mmax) >= M+4*h+7:
        ans.append(2*L-1)
    if simple:
        if not ans:
            return None
        return lower_endpoint(min(ans),n,h,L,g)

    # Reserve the longest light initial segment of weight strictly below L.
    # The height t of the next position must occur in the following loop.
    worst = 0
    for t in range(1,L+1):
        m = min(mmax,h*t-1)
        if (m+1)*t < L or n-m > (L-t+1)*h:
            continue
        Wt = max(W, cheap(m,h)+(t-1)*(n-m)+cheap(n-m,h))
        candidates = ans + after(n-m,h,L,t,t,g,Wt,tight)
        if 2*(n-m) >= M+(4-t%2)*h+7:
            candidates.append(2*L-1)
        if not candidates:
            return None
        worst = max(worst,min(candidates))
    assert worst > 0
    return lower_endpoint(worst,n,h,L,g)


@lru_cache(maxsize=4096)
def refine(h, g, R, J):
    """Endpoint improvement from the limited number of omissions below R."""
    minW = cheap((R-1)*h+1,h)
    best = 10**6
    # First use just distinct-height pairs. This is quicker for long ranges.
    for M in range(3,min(R,151)):
        z = J//(R-M)
        j = 2*((z+1)//h+1)+1
        if j >= best:
            continue
        s = 2*j-2+z//h
        if s >= M or h*s*(s+1) > minW:
            continue
        if 2*s+3-2*j+cheap(h*M-z,h)-cheap(h*s,h) >= R+J:
            best = j
    # Singletons and all pairs, using g different shifts by kernel sums.
    for M in range(2,min(R,48)):
        z = J//(R-M)
        if h*M <= z:
            continue
        for s in range(1,min(M+1,24)):
            if 2*s < s+1+z//h:
                continue
            first = 1
            for j in range(1,2*s+1):
                p = min(j-1,2*s+1-j)
                loop = min(h,g*(h & -h)) if j%2 == 0 else 0
                reps = (p*g*h-loop+1)//2 + g*int(j <= s)-g*z
                if reps < 2:
                    first = j+1
                    if first >= best:
                        break
                    continue
                width = j-first+1
                if width < s+1+z//h or h*s*(s+1)-2*j > minW:
                    continue
                if width+cheap(h*M-z,h)-cheap(h*s,h) >= R+J:
                    best = min(best,first)
                    if best == 1:
                        return 1
                    break
    return best


def slack(k, h, a, B, case):
    """case 0 means a small odd order, case 1 means small support."""
    D = 2*B-2+case
    return D + ((2*a-h+1-case)*k+a*(h-a)+6*case-4)//(2*h)


@lru_cache(maxsize=32768)
def endpoint(k, h, a, B, case, budget=None):
    assert k >= 20 and B >= 1 and 2*a <= h
    R = (k-a+h-1)//h
    J = slack(k,h,a,B,case) if budget is None else budget+2*B-1-cheap(k-a,h)
    if J < 0:
        return True
    if a == h//2:
        assert h in (1,2,3,4,5,6,7,9)
        if h == 1:
            m = R-1-J
            if m >= 4 and m*(m+1)//2-5 >= R+J:
                return True
        elif h in (3,5):
            if J < R-1:
                for m in range(1,R):
                    z = J//(R-m)
                    if z < h and cheap(h*m-z,h)-1 >= R+J:
                        return True
        else:
            for m in range(1,R):
                z = J//(R-m)
                if z <= h-2 and cheap(h*m-z,h) >= R+J:
                    return True
    better = refine(h,kernel(h,a),R,J)
    return better < B and endpoint(k,h,a,better,case,budget)


def finish(k, h, B):
    a = cap(h)
    for case in ((0,1) if h%2 else (1,)):
        if slack(k,h,a,B,case) >= 0:
            if not all(endpoint(k,h,j,B,case) for j in range(a,-1,-1)):
                return False
    return True


def cost(c, h, B):
    a = cap(h)
    return (4*B-2)*h - (h-2*a)*c + a*(h-a)


def profile(c, gamma, k, simple=False):
    """Return a common upper bound for the restoration costs at this c.
    Validity of the endpoint argument is required at every m >= k.
    """
    worst = 0
    assert 25 <= c <= k
    for h in range(1,(gamma*c-1)//1000+1):
        L = (gamma*c-1)//(1000*h)
        a = cap(h)
        lo = max(0,c-L*h)
        if lo > a:
            continue
        B = seed(h,L,c-a,kernel(h,lo) if not simple else 1,simple)
        if not simple and (not B or cost(c,h,B) > 16*c or not finish(k,h,B)):
            # Try each possible exact number of kernel positions in the tail.
            bounds = [seed(h,L,c-i,kernel(h,i)) for i in range(lo,a+1)]
            if not all(bounds):
                return None
            B = max(bounds)
        if not B or not finish(k,h,B):
            return None
        worst = max(worst,cost(c,h,B))
    return worst
