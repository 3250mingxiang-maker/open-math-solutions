"""Verify fixed-order descents with exact integer arithmetic.

The conjectures are not assumptions. The only earlier numerical inputs are
the support lower bounds already verified by audit_threshold.py and the
small-group checks of replay.py. We use the independent interval routines
of audit_threshold, never the descent search or its C++ loss calculation.
"""

if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json

import audit_threshold as prior
import audit_rows as occupancy

HOME = Path(__file__).resolve().parent
INPUTS = json.loads((HOME/'certificate.json').read_text())['inputs']


def unique_keys(items):
    obj = dict(items)
    assert len(obj)==len(items)
    return obj


def integral(t):
    if isinstance(t,list):
        for a in t:
            integral(a)
    else:
        assert type(t) is int


@lru_cache(None)
def divs(n):
    small = [j for j in range(1,isqrt(n)+1) if not n%j]
    return tuple(small+[n//j for j in reversed(small) if j*j != n])


def ceiling(a,b):
    return -(-a//b)


def maximum(h,i):
    bound = prior.capacity(h)
    if i==0 and not h%2 and 2*bound==h:
        bound -= 1
    return bound


def centre(h,i,a):
    u = prior.kernel_sums(h,a)
    if i==0 and a==3:
        u = max(u,7)
    return max(u,(a+1-i)<<i)


def floor_support(c,i):
    if c==96:
        w = prior.min_support(c)
    else:
        w = min(INPUTS[k][c] for k in range(int(i>0),i+1))
    return max(w,prior.Y[c],(c-i+1)<<i,7*int(c==3 and i==0))


def directions(c,i):
    return (2*ceiling(c-i,1<<i)+1)<<i


def immediate(N,c,i,U):
    if N<=128 and U<prior.min_support(c):
        return True
    return U<floor_support(c,i) or directions(c,i)>N


def min_aperiodic():
    out=[1]
    for n in range(1,97):
        values=[1]
        for r in range(n):
            k=n-r
            size=values[-1]
            # Smallest possible next size from an average over k directions.
            values.append(max(size+1,ceiling(size*(2*k+1-size),k)))
        out.append(max(values[n-r]+out[r]-1 for r in range(n)))
    return out


APER=min_aperiodic()


@lru_cache(65536)
def layer_tests(n,h,L,g):
    # If a row is used strictly between its empty and full choices, we
    # reserve one position on each side. The remaining row fills progressions.
    a=ceiling(n,L)
    if a<L+1:
        return ()
    needed=max((h*(L//d)+d-1 for d in range(2,L+1)),default=0)
    results=[]
    if needed+2<=n:
        b=a-int(h%2==0)
        results.append((L**2,h if b+g>h else max(g,b),b+g>=h+2))
    if L>1 and needed+4<=n:
        b=ceiling(2*n,L)
        r=b-2*int(h%2==0)
        if b>=h+2 and r>h:
            results.append((L*L+L-1,h,r>h+1))
    return tuple(results)


def starter(n,h,L,g):
    return occupancy.start(h,n,L,g)


@lru_cache(131072)
def check_rectangle(c,h,i,L,B):
    assert i+1<c<=96 and 0<h<=2*c and 0<=i<=6 and h%(1<<i)==0
    assert 1<=L and L*h<=2*c and B>=1
    lo=max(c-h*L,i)
    hi=min(maximum(h,i),c-1)
    assert lo<=hi
    known=starter(c-hi,h,L,min(centre(h,i,a) for a in range(lo,hi+1)))
    if known and known<=B:
        return
    for a in range(lo,hi+1):
        n=c-a
        g=centre(h,i,a)
        if g>h:
            continue
        bound=starter(n,h,L,g)
        if bound and bound<=B:
            continue
        if any(first<=B and width==h and twice
               for first,width,twice in layer_tests(n,h,L,g)):
            continue
        assert occupancy.occupancy(h,L,n,g,B), (c,h,i,L,B,a)


def final_level(k,h,a,B,kind,budget):
    assert 2*a<=h and k>a and k>=20
    R=ceiling(k-a,h)
    t=B
    while True:
        J=2*t-2+kind+((1-kind+2*a-h)*k+a*(h-a)+6*kind-4)//(2*h)
        if budget is not None:
            precise=budget+2*t-1-prior.mass(k-a,h)
            assert precise<=J
            J=precise
        if J<0:
            return True
        if 2*a>=h-1:
            assert h in [1,2,3,4,5,6,7,9]
            for j in range(1,R):
                z=J//(R-j)
                if h==1:
                    done=(z==0 and j>=4 and j*(j+1)//2>=R+J+5)
                elif h==3 or h==5:
                    price=R+int(budget is not None and k-a==R*h)
                    omitted=J//(price-j)
                    done=J<price-1 and omitted<h and prior.mass(h*j-omitted,h)>R+J
                else:
                    done=z+2<=h and prior.mass(h*j-z,h)>=R+J
                if done:
                    return True
        new=prior.improve(h,prior.kernel_sums(h,a),R,J)
        if not 1<=new<t:
            return False
        t=new


@lru_cache(131072)
def at_end(m,h,i,B,kind,budget):
    if m<20 or kind<0 or maximum(h,i)>=m:
        return False
    return all(final_level(m,h,a,B,kind,budget) for a in range(i,maximum(h,i)+1))


def covered(m,N,E,i,B,c,h,history):
    q=N//h
    for j in range(c,m+1):
        width=prior.mass(max(0,j-maximum(h,i)),h)-2*B+1
        if width>=q or width*h>history[j]:
            return True
        if j<m and width<q//2 and 2*h*width<=history[j+1]:
            return False
    kind=-1
    if history[m]<=m*m//2+1:
        kind=1
    elif N%2 and N<=m*(m+1)//2-2 and (E<N or m%5!=2 or N!=m*(m+1)//2-3):
        kind=0
    return at_end(m,h,i,B,kind,min(q-1,history[m]//h) if N<=1050 else None)


@lru_cache(262144)
def lift_cases(c,i,h,L):
    R=h*L
    out=[]
    for e in range(1,c-i+1):
        a=c-e
        if a>maximum(h,i) or e>R:
            continue
        g=centre(h,i,a)
        if g>h:
            continue
        # Delta for the last summand of maximum height. The quotient
        # has order R. Consider each possible period of its support.
        v=min(R,APER[e-1]+g-1)
        for s in divs(R):
            if 1<s and R//s>=3:
                insider=s-1+min(a,prior.capacity(gcd(s,h)))
                v=min(v,s*(1+max(1,c-1-insider)))
        factor=3*g+int(i==0 and a in (1,2))
        def positive(j):
            return g+ceiling(3*j*j+factor*j,6)
        total=max(positive(e),positive(e-1)+v)
        maxwt=sum(L-j//h for j in range(e))
        tests=layer_tests(e,h,L,g)
        if L==1 and h<=50:
            layers=occupancy.one_height(h,c,e,g)
            total=max(total,sum(w[0] for w in layers))
            lower=next((j+1 for j in range(e//2,-1,-1) if layers[j][1]<h),1)
            if lower<=e//2:
                tests=(*tests,(lower,h,True))
        if R<=2*c:
            b=starter(e,h,L,g)
            if b:
                tests=(*tests,(b,h,True))
        out.append((total,v,maxwt,tests,e,g))
    return tuple(out)


@lru_cache(200000)
def missing(h,L,e,g):
    """Test all possible last non-generating prefixes."""
    ceiling_heights=[L-(e-j)//h for j in range(1,e+1)]
    full=[max(0,h*y-max(j,g,min(g+APER[j-1]-1,2*(j-1))))
          for j,y in enumerate(ceiling_heights,1)]
    best=sum(full)
    for m in range(1,e):
        top=ceiling_heights[m-1]
        if 2*max(m,g)>h*top:
            continue
        old=sum(h*(top-2*((m-j)//h))-max(g,j) for j in range(1,m+1))
        best=max(best,old+sum(full[m:]))
    return best+h-g



@lru_cache(50000)
def ignore_wrap(h,L,e,g,q,U):
    """All possible prefix counts. A positive result excludes W >= q."""
    slack=h*q-U-1
    if slack<0:
        return False
    sizes=range(e+1)
    heights=[0]+[L-(e-j)//h for j in range(1,e+1)]
    maxima=[sum(heights[:j+1]) for j in sizes]
    basic=[g+ceiling(j*(j+g),2) for j in sizes]
    lower=[max(g,j) for j in sizes]
    gain=[0]+[max(j,g,min(g+APER[j-1]-1,2*j-2)) for j in range(1,e+1)]
    penalty=[max(0,h*l-v) for l,v in zip(heights,gain)]
    cost=[sum(penalty[j+1:]) for j in sizes]
    for J in range(1,e):
        z=heights[J]
        if 2*lower[J]>h*z:
            continue
        later=sum(penalty[J+2:])+min(h*heights[J+1]-basic[J],penalty[J+1])
        t=0
        # Cost of not knowing the heights from u+1 through J.
        bound=[]
        for u in reversed(range(J+1)):
            if u<J:
                t+=h*(z-2*((J-1-u)//h))
            bound.append(t-sum(lower[u+1:J+1])+later)
        # Computing from the empty prefix can also use the estimate
        # on the entire support of size J.
        if t+h-basic[J]+later<=slack:
            continue
        for j,amount in enumerate(reversed(bound)):
            cost[j]=max(cost[j],amount)
    tests=[slack-add for add in cost]
    room=[max((basic[k]+tests[k])//h-1-maxima[k]
              for k in range(j,e+1))+maxima[j] for j in sizes]
    if any(x>=y for x,y in zip(room,maxima)):
        return True
    if h>110 or L>38 or e*L>2100 or L>5 and h*L>2*e+8:
        return False
    return occupancy.check_prefix(h,L,e,g,q,tests,room)


def adjusted(m,N,E,c,i,h,e,B,history,W,initial):
    q=N//h
    a=c-e
    for j in range(c,m+1):
        remaining=max(0,j-c-(maximum(h,i)-a))
        width=max(W+prior.mass(remaining,h),prior.mass(max(0,j-maximum(h,i)),h))+1-2*B
        if width*h>history[j] or width>=q:
            return True
        if j<m and width<q//2 and 2*h*width<=history[j+1]:
            if width<1:
                return False
            separated=False
            for t in range(a,min(j-e,maximum(h,i))+1):
                # t is the current number inside the height-zero group.
                r=j-t
                addition=prior.mass(r-e,h)
                size=max(W+addition,prior.mass(r,h))+1-2*B
                if size>=q//2 or 2*size*h>history[j+1]:
                    continue
                side=centre(h,i,t)
                if side>h:
                    continue
                lifted=max(initial+h*addition,h*size+2*side,
                           side+ceiling(r*(r+side),2))
                excess=max(0,size+2*B-(q-q//2))
                if lifted+h*(size-excess)<=history[j+1]:
                    separated=True
                    break
            if separated:
                return False
    kind=-1
    if history[m]<=m*m//2+1:
        kind=1
    elif N%2 and N<=m*(m+1)//2-2 and (E<N or m%5!=2 or N!=m*(m+1)//2-3):
        kind=0
    return at_end(m,h,i,B,kind,min(q-1,history[m]//h) if N<=1050 else None)


def rule_out(N,E,c,i,h,L,U,delta,m,history):
    q=N//h
    for size,v,top,tests,e,g in lift_cases(c,i,h,L):
        missing_edges=(1 if e==1 else 2)*(h-min(h,2**(c-e)))
        low=L+max(prior.mass(e-1,h),ceiling(U-delta+missing_edges,h)-1)
        need=max(size-U,v-delta)
        if need>0:
            low=max(low,q-1+ceiling(need,h))
        initial=max(size,U-delta+(1<<i))
        for edge,mass,is_double in tests:
            if is_double:
                top=min(top,q+2*edge-2)
            if mass*q>U:
                top=min(top,U//mass+2*edge-1)
        if low>top:
            continue
        if any(is_double and adjusted(m,N,E,c,i,h,e,edge,history,low,initial)
               for edge,mass,is_double in tests):
            continue
        # First check the weight and interval restrictions. Avoid a
        # full prefix calculation when a cheaper test already suffices.
        if top>=q and missing(h,L,e,g)<N-U:
            top=q-1
        if low>top:
            continue
        def restore(B,W):
            return adjusted(m,N,E,c,i,h,e,B,history,W,initial)
        if top>=q and N<=1050:
            if ignore_wrap(h,L,e,g,q,U):
                top=q-1
        if low>top:
            continue
        assert (L<=38 and h<=110 and not occupancy.layers_fit(h,L,e,g,q,U,low,top,restore)), (N,c,i,h,L,U,delta,size,v,top,low,e,g)


@lru_cache(None)
def doubled(N,i,x):
    half=ceiling(5*x,2)
    d=2**i
    for b in divs(N):
        if b%d!=0:
            continue
        a=maximum(b,i)
        if a<i:
            continue
        outside=max(0,x-d*(2*(a-i)+1))
        for j,units in ((3,2),(4,1)):
            s=b*units
            if x<=j*s+b and outside<=j*s:
                half=min(half,x+(2*j-1)*s)
    return half



@lru_cache(300000)
def lift_additions(c,i,h,L):
    """For the two projections of the lifted group, try every possible
    stabilizer size, kernel intersection and quotient image size."""
    d=2**i
    x=directions(c,i)
    def inside(b):
        return min(b,d*(1+2*(min(maximum(b,i),c-1)-i)))
    def profile(m):
        q=m*L*h
        base=max(ceiling(x+1,2),x-h) if m==2 else max(ceiling(x,3),ceiling(x-inside(h),2))
        sizes=[0,base]+[q]*11
        for s in divs(q):
            if s%d or q<6*s:
                continue
            index=q//s
            least=index
            for v in divs(gcd(s,h)):
                if v%d or m*L*v%s:
                    continue
                p=m*L*v//s
                noncentral=min(p-1,2)
                # Test j in the quotient of order index.
                for j in range(max(3,ceiling(base,s)),min(least,index//2+1)):
                    paths=min(h//v,j-noncentral)
                    if m==2:
                        if (s//v)%2 and (j==3 or (j%2 and index%4==2)):
                            continue
                        upper=j*s-(v-inside(v))+paths*v
                    else:
                        extra=(paths-1)*v+inside(v)
                        upper=2*j*s+min(inside(h),extra)
                    if upper>=x:
                        least=j
                        break
            if least<index:
                for r in range(2,13):
                    sizes[r]=min(sizes[r],q-(index-1-r*(least-1))*s)
        # The image modulo 2g in odd kernel has a unique involution.
        for j in range(1,13):
            if q%2 and sizes[j]%2==0 or m==2 and h%2 and sizes[j]%2:
                sizes[j]+=1
        return sizes
    one=profile(1)
    two=profile(2)
    return tuple([0,0]+[max(two[r],one[r]+one[r-1]) for r in range(2,13)])


@lru_cache(150000)
def lift_growth(N,E,c,i,R,k,fixed=None):
    x=directions(c,i)
    pairs=doubled(N,i,x)-x
    absolute=[N+1]*13
    difference=[N+1]*13
    for h in divs(N):
        if E%(N//h) or h%(1<<i):
            continue
        lo=ceiling(max(R,c-maximum(h,i)),h)
        for L in range(lo,(N-1)//(2*k*h)+1):
            if fixed and fixed!=(h,L):
                continue
            gain=lift_additions(c,i,h,L)
            last=x
            for r in range(2,13):
                inc=min(pairs,2*h*L) if r==2 else (r-1)*min(4*h*L,3*x)
                size=x+(inc if r==2 else ceiling(inc,2))
                last=max(last+gain[r],size)
                debt=h*max(0,2*r*L+1-N//h)
                absolute[r]=min(absolute[r],last-debt)
                difference[r]=min(difference[r],gain[r]-debt)
    return absolute,difference


def grow(N,E,c,i,R,injective,limit,fixed=None):
    # Store lower bounds in each potentially aperiodic quotient. Computing
    # in parallel allows rounding the absolute bound back up in each one.
    d=1<<i
    x=directions(c,i)
    rows={}
    limits={}
    for h in divs(N):
        q=N//h
        if q<4 or h%d:
            continue
        a=max(3,ceiling(x,h),1+ceiling(2*(c-maximum(h,i)),h))
        if q%2 and not a%2:
            a+=1
        if a>=q:
            continue
        rows[h]=[0,a]
        sizes=max(1,ceiling(R,h),ceiling(c-maximum(h,i),h))
        limits[h]=sizes if E%q==0 else N+1
    ball=[d]
    for r in range(1,limit+1):
        n=N
        delete=[]
        for h,V in rows.items():
            q=N//h
            v=1+r*(V[1]-1)
            for k in range(1,1+r//2):
                a,b=V[k],V[r-k]
                if a+b>q:
                    v=q
                    break
                gain=a-1
                if a<=2*k*limits[h] and (q%2 or a+b<q):
                    gain+=1
                v=max(v,gain+b)
            if q%2 and not v%2:
                v+=1
            if v>=q:
                delete.append(h)
            else:
                n=min(n,v*h)
                if r>1:
                    V.append(v)
        for h in delete:
            del rows[h]
        if 2<=r<=injective:
            if r==2:
                extra=min(2*R,doubled(N,i,x)-x)
            else:
                extra=min(2*(r-1)*R,ceiling(3*(r-1)*x,2))
            n=max(n,x+extra)
            if r>=4:
                t=ball[-1]
                u=2*r+1
                z=4*r-1
                # Eliminate the unknown size of the highest row.
                generic=t+min(2*R,ceiling(u*x,6))
                layers=min(u*R,t+2*R,ceiling(3*z*t+u*z*x,u+3*z))
                n=max(n,generic,layers)
        if N<=1200 and injective>=2 and 2<=r<=12:
            amin,dmin=lift_growth(N,E,c,i,R,injective,fixed)
            n=max(n,amin[r],ball[-1]+dmin[r])
        n=d*ceiling(n,d)
        assert n>=ball[-1]
        ball.append(n)
        if n>=N:
            break
        for h,V in rows.items():
            t=max(V[-1],ceiling(n,h))
            V[-1]=t+int(N//h%2==1 and t%2==0)
    return ball


@lru_cache(65536)
def sin_square(k,n):
    assert 0<2*k<=n
    x=Fraction(3141592*k,1000000*n)
    low=x-x**3/6+x**5/120-x**7/5040
    assert 0<low<1
    sq=low**2
    return sq.numerator,sq.denominator


def better(num,den,k,n):
    a,b=sin_square(k,n)
    return a*num>b*den


def energy(weights,b,p,q):
    """Return numerator and denominator of a lower bound on b^2 a_*^2.
    p/q bounds the smaller-side density. The witnesses here are obtained
    by finding an active prefix, then summing the actual positive parts.
    """
    occupied=overlap=0
    for v,n in weights:
        if p*(b*b-overlap)>=v*(b*q-p*occupied):
            break
        occupied+=n
        overlap+=n*v
    X=p*(b*b-overlap)
    Y=b*q-p*occupied
    assert Y>0 and 0<=X*q<=Y*b*p
    total=sum(n*max(0,v*Y-X)**2 for v,n in weights)
    return p*q*total-b*(b*p*Y-q*X)**2, b*p*(q-p)*Y*Y


def older_terms(A,b,delta,left,c,U,history):
    if not history or A[1]!=2*c+1:
        return False
    costs=[v-U for j,v in history.items() if j>c]
    if not costs:
        return False
    for t in range(delta):
        size=b-t if left else b+t
        step=delta-t
        lower=size
        for j in range(1,len(A)):
            lower+=(A[j]-A[j-1])*(size-j*step)
        other=max(0,size-2*step)
        lower+=2*sum(max(0,size-step_cost-t-other) for step_cost in costs)
        if lower<=size**2:
            return False
    return True


@lru_cache(200000)
def cylinder_bound(h,L,need):
    W=h*L
    ans=Fraction(1,4)
    for m in divs(W):
        if m<2:
            continue
        j=max(1,ceiling(2*((m*need-1)//W),3))
        # j is a lower bound on floor(2um), an integer.
        assert 1+j+(j//2)>=ceiling(m*need,W)
        for r in divs(gcd(m,h)):
            if (r*L)%m:
                continue
            required=max(j,(m//r)*((r*need-1)//W))
            if required*ans.denominator<2*m*ans.numerator:
                ans=Fraction(required,2*m)
    return ans


@lru_cache(300000)
def phase_cap(N,c,E,i,R,k):
    top=(N-1)//(2*k)
    if 2*R>=N:
        return Fraction(1,2)
    t=Fraction(1,4)
    for h in divs(N):
        if h%(1<<i) or E%(N//h):
            continue
        need=max(1,c-maximum(h,i))
        for L in range(ceiling(max(need,R),h),1+top//h):
            t=min(t,cylinder_bound(h,L,need))
    return max(t,Fraction(directions(c,i),10*top))



@lru_cache(120000)
def exact_angle(c,h,L):
    """Refine the phase count using the signed points in the kernel."""
    W=h*L
    best=Fraction(1,4)
    def count(a):
        return min(a,1+2*maximum(a,0))
    for m in divs(W):
        if m==1:
            continue
        for j in range(1,ceiling(m,2)):
            if 2*m*best<=j:
                break
            possible=False
            for r in divs(gcd(h,m)):
                if (r*L)%m:
                    continue
                # The kernel has h/r positions per phase.
                multiplicity=h//r
                centre=min(count(h),count(multiplicity)+2*multiplicity*((r*j)//(2*m)))
                positive=min(W//m*(1+j+j//2),L*multiplicity*(1+r*j//m))
                if positive>=1 and 2*positive+centre>=2*c+1:
                    possible=True
            if possible:
                best=Fraction(j,2*m)
                break
    return max(best,Fraction(2*c+1,10*W))


@lru_cache(131072)
def angular_budget(N,c,E,i,b,delta,R,k,fixed=None):
    H=(N-1)//(2*k)
    def reciprocal(a,b):
        if 2*a>=b:
            return Fraction(1)
        p,q=sin_square(a,b)
        return Fraction(q,p)
    alpha=exact_angle(c,*fixed) if fixed else phase_cap(N,c,E,i,R,k)
    ordinary=reciprocal(alpha.numerator,alpha.denominator)
    if 2*R>=N:
        return ordinary
    rest=Fraction(0)
    for pos in range(R,(N-1)//2+1,R):
        value=reciprocal(pos,N)
        if value<=ordinary:
            break
        rest+=2*value*(value-ordinary)
    return ordinary+rest*delta**2/(b*(N-b))


def moment_step(N,E,c,i,U,R,amount,history,initial,fixed=None):
    d=1<<i
    if amount==d:
        return True
    delta=amount-d
    b=min(U-2*d,N-U+2*d)
    if not 0<delta<b:
        return False
    # Round to a realizable positive height times its kernel size.
    possible=[N]
    for h in divs(N):
        q=N//h
        a=max(1,ceiling(R,h),ceiling(c-maximum(h,i),h))
        if h%d==0 and E%q==0 and 2*a<q:
            possible.append(a*h)
    R=min(possible)
    limit=min((b-1)//delta,64)
    k=initial
    while True:
        A=grow(N,E,c,i,R,k,limit,fixed)
        if A[-1]>N:
            return True
        left=(b==U-2*d)
        identity=left or (A[1]-d)*delta>=b*d
        weights=[(b-r*delta,A[r]-A[r-1]) for r in range(1,len(A))]
        if sum(z*n for z,n in weights)+d*(b if identity else b-delta)>b*b:
            return True
        if i==0 and older_terms(A,b,delta,left,c,U,history):
            return True
        reserve=identity and (left or 3*delta<=b)
        if reserve:
            weights.insert(0,(b,d))
        else:
            weights[0]=(b-delta,A[1])
        slack=0
        if not left:
            for t in range(d,delta,d):
                side=b+t
                required=d*side+sum((A[j]-A[j-1])*(side-j*(delta-t)) for j in range(1,len(A)))
                if required<=side*side:
                    slack=t
        p,q=min(2*(b+slack),N),2*N
        num,den=energy(weights,b,p,q)
        den*=delta*delta
        if num<=den:
            return False
        if 2*R>=N or better(num,den,R,N):
            return True
        new=k
        while new<limit and better(num,den,1,2*(new+1)):
            new+=1
        if k==new:
            return initial>=2 and Fraction(num,den)>angular_budget(N,c,E,i,b,delta,R,initial,fixed)
        k=new


def moments(N,E,c,i,U,R,amount,history=None):
    if moment_step(N,E,c,i,U,R,amount,history,1):
        return True
    # For a minimum cost of H, try the full range of radii below N/(2H).
    # Once the lower bound on H suffices by itself, no assumption of
    # existence of the lift is needed for the remaining cases.
    while True:
        possible=[N]
        for h in divs(N):
            q=N//h
            height=max(1,ceiling(R,h),ceiling(c-maximum(h,i),h))
            if h%(1<<i)==0 and E%q==0 and 2*height<q:
                possible.append(height*h)
        H=min(possible)
        k=(N-1)//(2*H)
        if k<2:
            return False
        if not moment_step(N,E,c,i,U,H,amount,history,min(64,k)):
            if N>760 or i or k>20:
                return False
            for h in reversed(divs(N)):
                if E%(N//h):
                    continue
                lower=ceiling(max(H,c-maximum(h,i)),h)
                for L in range(lower,(N-1)//(2*h*k)+1):
                    if not moment_step(N,E,c,i,U,h*L,amount,history,k,(h,L)):
                        return False
        R=(N-1)//(2*k)+1
        assert R>H
        if moment_step(N,E,c,i,U,R,amount,history,1):
            return True


def radius(N,m,E,i,c,history,boxes,step,R):
    if R==1:
        return
    for h in divs(N):
        q=N//h
        if h>=R or h%(1<<i) or E%q:
            continue
        high=min((R-1)//h,(q-1)//2)
        low=max(1,ceiling(c-maximum(h,i),h))
        if low>high:
            continue
        for L,t in boxes.get((c,h,i),[]):
            if L>=low and covered(m,N,E,i,t,c,h,history):
                low=L+1
                if low>high:
                    break
        for L in range(low,high+1):
            rule_out(N,E,c,i,h,L,history[c],step-(1<<i),m,history)


class Audit:
    def __init__(self,data):
        assert set(data)=={'claims','anchors','rectangles','paths'}
        for val in data.values():
            integral(val)
        self.claims=data['claims']
        assert self.claims and self.claims==sorted(self.claims)
        assert len(set(map(tuple,self.claims)))==len(self.claims)
        self.anchors=data['anchors']
        assert self.anchors==sorted(self.anchors)
        assert len(set(map(tuple,self.anchors)))==len(self.anchors)
        self.boxes=defaultdict(list)
        for c,h,i,L,t in data['rectangles']:
            check_rectangle(c,h,i,L,t)
            self.boxes[c,h,i].append((L,t))
        for row in self.boxes.values():
            row.sort(reverse=True)
        self.paths={}
        for path in data['paths']:
            assert len(path) in [6,7]
            key=tuple(path[:-1])
            steps=path[-1]
            assert key not in self.paths
            assert steps and isinstance(steps,list)
            self.paths[key]=steps
        self.done=set()
        self.reductions=0
        self.hits=0
        self.steps=0

    def subgroups(self,N,m,E,i,B,proper,bonus=0):
        d=2**i
        bound=B-B%d
        for h in divs(N):
            if h%d or (proper and h==N):
                continue
            target=min(h,bound)
            if immediate(h,m,i,target):
                continue
            if proper:
                self.reductions+=1
            key=(h,m,gcd(h,E),i,target)
            if bonus and h==N and i==0:
                assert not proper and B==N
                key+=bonus,
            self.check(key)

    def check(self,key):
        if key in self.done:
            return
        N,m,E,i,B=key[:5]
        fixed=[]
        if len(key)==6:
            assert i==0 and B==N and key[-1] in [32,49,52,54]
            fixed=[4,8,16,32]
            if key[-1]>32:
                fixed.append(key[-1])
        assert 1<=E<=N<=4557 and not N%E and B<=N and B%(1<<i)==0
        assert i+1<m<=96
        history={m:B}
        c=m
        for row in self.paths[key]:
            assert c>=i+2 and 2<=len(row)<=3
            U=history[c]
            assert not immediate(N,c,i,U)
            step,R=row[:2]
            analytic=row[-1] if len(row)==3 else step
            self.subgroups(N,c-1,E,i,U//2,True)
            if m-c<len(fixed):
                assert row==[U-(N+2-fixed[m-c]),0]
            else:
                assert (1<<i)<=step<=analytic and 1<=R<=N
                assert step%(1<<i)==analytic%(1<<i)==0
                radius(N,m,E,i,c,history,self.boxes,step,R)
                assert moments(N,E,c,i,U,R,analytic,history),(key,c,U,row)
            self.hits+=int(R>1)
            self.steps+=1
            c-=1
            history[c]=U-step
        assert immediate(N,c,i,history[c]),(key,c,history[c])
        self.done.add(key)

    def verify(self):
        for claim in self.claims+self.anchors:
            n,m,E=claim[:3]
            bonus=0
            if len(claim)==4:
                assert n<=550 and claim[3] in [32,49,52,54]
                bonus=claim[3]
                assert claim in self.anchors
            else:
                assert len(claim)==3 and claim in self.claims
            assert 324<=n<=4557 and 26<=m<=96 and 1<=E<=n and n%E==0
            assert 128*(m-6)>n
            for i in range(7):
                self.subgroups(n,m,E,i,n,False,bonus)
        assert self.paths.keys()==self.done


def failure(f,*args):
    try:
        f(*args)
    except (KeyError,AssertionError):
        return 1
    raise AssertionError("invalid record accepted")


def corruptions(verified):
    checks=0
    def changed(key,path):
        t=Audit.__new__(Audit)
        t.boxes=verified.boxes
        t.paths=verified.paths.copy()
        t.done=set()
        t.steps=t.hits=t.reductions=0
        if path is None:
            del t.paths[key]
        else:
            t.paths[key]=path
        t.check(key)
    key=next(k for k,s in verified.paths.items() if len(k)==5 and len(s)>2)
    steps=verified.paths[key]
    n,m,E,i,B=key
    checks+=failure(changed,key,None)
    checks+=failure(changed,key,steps[:-1])
    checks+=failure(changed,key,[[B+2*(1<<i),1]]+steps[1:])
    checks+=failure(changed,key,[[0,1]]+steps[1:])
    checks+=failure(changed,key,[[steps[0][0],n+1]]+steps[1:])
    box=next(iter(verified.boxes))
    L,_=verified.boxes[box][0]
    checks+=failure(check_rectangle,*box,L,0)
    assert not moments(n,E,m,i,B,1,B+2*(1<<i))
    for k,s in verified.paths.items():
        if len(k)==6 and len(s)>4:
            checks+=failure(changed,k,[[s[0][0]+1,0]]+s[1:])
            x=s.copy()
            x[3]=[x[3][0],1]
            checks+=failure(changed,k,x)
            break
    return checks+1


def coverage(claims,anchors):
    proved=defaultdict(list)
    for n,m,E in claims:
        proved[n].append((m,E))
    tbl=json.loads((HOME/'projection.json').read_text())
    assert (tbl['first'],tbl['last'])==(324,4557)
    jobs=[]
    left=Counter()
    new=Counter()
    bridges=Counter()
    seen=set()
    for g,target,earlier in tbl['proof']:
        n=prod(g)
        assert tuple(g) not in seen
        seen.add(tuple(g))
        here=any(m<=target and E%g[-1]==0 for m,E in proved[n])
        if not here and not earlier:
            choices=[(b,m) for N,m,E,b in anchors
                     if n==N and m<=target and E%g[-1]==0]
            if choices:
                b,m=min(choices)
                jobs.append((tuple(g),m,b))
                here=True
        if here:
            bridges[n]+=1
        if not earlier:
            if here:
                new[n]+=1
            else:
                left[n]+=1
    print('Covered by descents',sum(bridges.values()),'types at',len(bridges),'orders')
    print('New over projection',sum(new.values()),'types at',len(new),'orders')
    print('Remaining after those two tests',sum(left.values()),'types at',len(left),
          'orders, largest',max(left,default=0))
    print('Conditional on cubes in',len(jobs),'types',flush=True)
    return left,jobs


def audit(source):
    raw=source.read_bytes()
    if source.suffix=='.gz':
        raw=gzip.decompress(raw)
    data=json.loads(raw,object_pairs_hook=unique_keys)
    t=Audit(data)
    print('Verified',len(data['rectangles']),'interval tests',flush=True)
    t.verify()
    print('Verified',len(t.claims),'claims,',len(t.anchors),'conditional,',len(t.done),'chains,',t.steps,
          'steps,',t.hits,'with a radius above one,',t.reductions,
          'uses of a smaller group',flush=True)
    print('Rejected',corruptions(t),'invalid inputs',flush=True)
    return coverage(t.claims,t.anchors)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',nargs='?',type=Path,default=HOME/'descent.json.gz')
    args=p.parse_args()
    prior.main()
    left,jobs=audit(args.input)
    assert not left
    import cubes
    cubes.verify(jobs)
    print('All projection and descent targets covered',flush=True)


if __name__=='__main__':
    main()
