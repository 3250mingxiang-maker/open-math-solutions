"""Independent checks for row estimates and occupancy in descent.json.gz.

This file and audit_descent.py never import the bound generator.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction
from functools import lru_cache
from math import comb, gcd
import re

import audit_threshold as prev


def matches(h,n,L,g,B):
    # An interval may have its centre outside the useful range. Only
    # its left endpoint and its contact with the preceding interval matter.
    d=1
    while h%(2*d)==0:
        d*=2
    possible=[]
    for j in range(2,min(24,n//2)+1):
        required=j+int(g==1)+int(gcd(j,h)!=1)
        for r in range(min(n-2*j,24)+1):
            ordered=2*(n-r)-h*L-d
            if ordered<=2*(required-1):
                break
            width=(ordered-2*(required-1)-1)//h
            centre=j*(L+1)
            if r>0 and 2*width*j<L-prev.ceil(n,h):
                break
            upper=centre+j*width+sum(1+a//h for a in range(n-r,n))
            possible.append((centre-j*width,upper))
    for a,b in sorted(possible,reverse=True):
        if b>=B-1:
            B=min(B,a)
    return B


@lru_cache(262144)
def start(h,n,L,g):
    if prev.mass(n,h)<L or g>h:
        return None
    B=prev.initial(n,h,L,g,False,tight=True)
    if not B:
        return None
    while B>1:
        before=B
        B=prev.bridge(h,n,L,g,B,all_centres=True)
        B=matches(h,n,L,g,B)
        if before==B:
            break
    return B


@lru_cache(None)
def fourier(h,r):
    """Check the middle coefficients one k at a time, with fractions."""
    if r<12 or r>64 or h==r:
        return frozenset()
    R=Fraction((h-r)**2,r*r)
    if h%2==1:
        R=min(R,Fraction(h*h,8*r*r))
    if R>=1:
        return frozenset()

    def average(m,a,b):
        # Integral of (a^2+b^2+2ab sqrt(R) cos(t))^m over the circle.
        z=a*a+b*b
        terms=[z**m]
        while 2*len(terms)<=m:
            j=len(terms)
            terms.append(terms[-1]*R*(a*b)**2*(m-2*j+2)*(m-2*j+1)/(j*z)**2)
        return (h-1)*terms[0]+Fraction(h-r,r)*sum(terms[1:])/R

    certified=set()
    b=24
    for a in range(1,b+1):
        bound=average(r//2,a,b)*average(r-r//2,a,b)
        for k in range(2,1+r//2):
            if k in certified:
                continue
            main=comb(r,k)
            if main>h and ((main-h)*a**k*b**(r-k))**2>bound:
                certified.add(k)
    return frozenset(certified)


def together(h,x,y):
    # Different count patterns mean disjoint families of choices.
    u,v=x
    w,z=y
    return max(u,w),max(v,z,u+w-h)


@lru_cache(8192)
def by_quotient(h,n,p,spread=False):
    """Lower bounds on all restricted sumsets at once in a prime quotient."""
    m=h//p
    def options(left,groups,minimum):
        if groups==1:
            if minimum<=left<=m:
                yield (left,)
            return
        first=max(minimum,left-(groups-1)*m)
        for b in range(first,left//groups+1):
            for rest in options(left-b,groups-1,b):
                yield (b,)+rest
    result=[]
    for sizes in options(n,p,0):
        if spread and max(sizes)==n:
            continue
        assert p in (2,3)
        current={(0,0):(1,0)}
        for row,count in enumerate(sizes):
            nxt={}
            for (old,residue),state in current.items():
                for chosen,new in enumerate(slots(m,count)):
                    target=old+chosen,(residue+row*chosen)%p
                    both=multiply(m,state,new)
                    nxt[target]=together(m,nxt.get(target,(0,0)),both)
            current=nxt
        value=[[0,0] for _ in range(n+1)]
        for (chosen,_),(a,b) in current.items():
            value[chosen][0]+=a
            value[chosen][1]+=b
        result.append(value)
    if not result:
        return ((h,h),)*(n+1)
    return tuple(tuple(min(z[k][j] for z in result) for j in (0,1)) for k in range(n+1))

@lru_cache(None)
def slots(h,n):
    """For each number chosen from a row, bound the numbers of group
    elements appearing with multiplicity at least one and at least two."""
    v=h
    while v%2==0:
        v//=2
    invol=h//v
    answers=[]
    for taken in range(n+1):
        k=min(taken,n-taken)
        if not k:
            answers.append((1,0))
            continue
        loss=k==2 and not n&(n-1) and h%n==0
        size=n-int(loss)
        repeat=0
        if k>=2:
            available=n+2-k
            missed=invol
            if k>2 and invol>1 and 2*(available+1)>h:
                missed=0
            distinct=(2*available-h-missed+1)//2
            if distinct>=1:
                size=h
            if distinct>=2 or k in fourier(h,n):
                size=repeat=h
        answers.append((size,repeat))
    if h>1 and all(h%j for j in range(2,h)):
        for k,(a,b) in enumerate(answers):
            answers[k]=max(a,min(h,1+k*(n-k))),b
    else:
        for p,limit in ((3,36),(2,50)):
            if h%p or h>limit:
                continue
            refined=by_quotient(h,n,p)
            for k,(x,y) in enumerate(refined):
                a,b=answers[k]
                answers[k]=max(x,a),max(y,b)
    if n>=2:
        old=slots(h,n-1)
        for k in range(1,n):
            a,b=answers[k]
            s,t=together(h,old[k-1],old[k])
            for r,z in ((k,old[k][0]),(n-k,old[k-1][0])):
                t=max(t,prev.ceil(n*z-(n-r)*h,r))
            answers[k]=max(a,s),max(b,t)
    assert all(0<=j<=k<=h for k,j in answers)
    return tuple(answers)


@lru_cache(None)
def minkowski(h,s,t):
    if not s or not t:
        return 0
    if s+t>h:
        return h
    return min(j*(1+(s-1)//j+(t-1)//j) for j in range(1,h+1) if h%j==0)


@lru_cache(131072)
def multiply(h,u,v):
    a,b=u
    c,d=v
    one=minkowski(h,a,c)
    two=max(minkowski(h,b,c),minkowski(h,a,d))
    if a+c>h+1:
        two=h
    elif a*c>h:
        two=max(two,prev.ceil(a*c-h,min(a,c)-1))
    assert 0<=two<=one<=h
    return one,two


def extend(h,profile,j,n):
    if not n:
        return profile
    arr=[(0,0)]*(len(profile)+j*n)
    for k,v in enumerate(slots(h,n)):
        for i,u in enumerate(profile):
            if not u[0]:
                continue
            index=i+j*k
            a,b=arr[index]
            if b==h:
                continue
            c,d=multiply(h,u,v)
            arr[index]=max(a,c),max(b,d,a+c-h)
    return arr


def singleton(L,n,B):
    runs={j:re.compile('1{%d,}'%j) for j in range(1,L+1)}
    def step(height,left,weight,one,two):
        if 2*B>weight+(L+1)*left-left*(left+1)//2:
            return True
        if not left:
            length=weight//2-B+1
            return ((two>>B)+1)%(2**length)==0
        total=weight+height*left+left*(left-1)//2
        if weight>=L:
            for run in runs[L-left+1].finditer(format(two,'b')[::-1]):
                if run.start()>B:
                    break
                if 2*(1+weight-run.end())<=total:
                    return True
        assert 1<=height<=L
        nxt=one<<height
        if not step(height+1,left-1,weight+height,one|nxt,two|(two<<height)|(nxt&one)):
            return False
        return left==L+1-height or step(height+1,left,weight,one,two)
    return step(1,n,0,1,0)


@lru_cache(65536)
def occupancy(h,L,n,g,B):
    assert 1<=n<=h*L and 1<=g<=h and B>=1
    if h==1:
        return singleton(L,n,B)

    def visit(height,left,profile):
        weight=len(profile)-1
        if weight+(L+1)*left-prev.mass(left,h)<2*B:
            return True
        if not left:
            return all(profile[j][1]==h for j in range(B,weight//2+1))

        total=weight+(height-1)*left+prev.mass(left,h)
        if weight>=L:
            run=0
            for j,(_,doubled) in enumerate(profile):
                run=run+1 if doubled==h else 0
                if j+1-run>B:
                    break
                if run>=L-(left-1)//h and 2*(weight-j)<=total:
                    return True
        assert height<=L
        for a in range(min(h,left),max(0,left-(L-height)*h)-1,-1):
            if not visit(height+1,left-a,extend(h,profile,height,a)):
                return False
        return True
    return visit(1,n,[(g,0)])



def check_integers(L,n,q,U,lo,hi,restores):
    """One point per layer. Count exact representations truncated at two."""
    import math
    patterns=[re.compile("1{%d,}"%j) for j in range(1,L+1)]
    bits=(1<<q)-1
    @lru_cache(None)
    def permitted(w,g):
        return restores(g,w)
    def walk(k,r,f,once,many):
        w=once.bit_length()-1
        if w+r*(2*L-r+1)//2<lo:
            return False
        smallest=w+L+(r-1)*(2*k+r-2)//2
        if smallest>hi:
            return False
        minimum=max(lo,smallest)
        if w>L-r:
            for run in patterns[L-r].finditer(format(many,"b")[::-1]):
                if 2*(w+1-run.end())<=minimum:
                    if permitted(minimum,max(1,run.start())):
                        return False
                    break
        if r==1:
            if math.gcd(f,L)!=1:
                return False
            total=w+L
            v=once<<L
            y=many|many<<L|(once&v)
            x=once|v
            missing=(~y)&((1<<(total//2+1))-1)
            if permitted(total,max(1,missing.bit_length())):
                return False
            single=double=0
            while x:
                shift=x&bits
                double|=(y&bits)|(single&shift)
                single|=shift
                x>>=q
                y>>=q
            return single.bit_count()<=U and bool(single&~double)
        for a in range(k,L-r+2):
            add=once<<a
            if walk(a+1,r-1,math.gcd(f,a),once|add,many|(many<<a)|(once&add)):
                return True
        return False
    return walk(1,n,0,1,0)

def layers_fit(h,L,n,g,q,U,low,high,restores):
    from math import gcd
    if h==1:
        assert g==1 and n<=L
        return check_integers(L,n,q,U,low,high,restores)
    def test(k,left,d,profile):
        w=len(profile)-1
        if w+left*(k-1)+prev.mass(left,h)>high or w+left*(L+1)-prev.mass(left,h)<low:
            return False
        if left<1:
            return False
        least=max(low,w+L+(left-1)*(k-1)+prev.mass(left-1,h))
        length=L-(left-1)//h
        if w>=length:
            run=0
            for t,(_,many) in enumerate(profile):
                run=run+1 if many==h else 0
                if run>=length and 2*(w-t)<=least:
                    if restores(max(1,t+1-run),least):
                        return False
                    break
        if k==L:
            if left<1 or left>h or gcd(d,L)!=1:
                return False
            wt=w+L*left
            if not low<=wt<=high:
                return False
            best=extend(h,profile,L,left)
            ordinary=[0]*q
            repeat=[0]*q
            for i,(s,t) in enumerate(best):
                r=i%q
                ordinary[r]=max(ordinary[r],s)
                repeat[r]=max(repeat[r],t)
            if sum(ordinary)>U or min(repeat)==h:
                return False
            gap=next((j+1 for j in range(wt//2,-1,-1) if best[j][1]<h),1)
            return not restores(gap,wt)
        if left<1:
            return False
        for a in range(max(0,left-(L-k)*h),min(h+1,left)):
            if w+a*k+(left-a)*(L+1)-prev.mass(left-a,h)<low:
                break
            if w+left*k+prev.mass(left-a,h)>high:
                continue
            if test(k+1,left-a,gcd(k,d) if a else d,extend(h,profile,k,a)):
                return True
        return False
    return test(1,n,0,[(g,0)])


def check_prefix(h,L,n,g,q,limits,room):
    """Bound the deficit at some positive prefix of each possible row list."""
    import math
    work=50000 if h==1 else 14000
    def feasible(r,remaining,total,divisor,profile):
        nonlocal work
        k=n-remaining
        if total<=room[k] or total+(L+1)*remaining-prev.mass(remaining,h)<q:
            return False
        if not remaining and (r!=L+1 or divisor!=1):
            return False
        work-=1
        if work<0:
            return True
        count=profile.bit_count() if h==1 else sum(profile)
        if h*(total+1)-count<=limits[k]:
            return False
        if remaining==0:
            return True
        if r>L:
            return False
        lo=max(0,remaining-(L-r)*h)
        hi=min(remaining-int(r<L),h)
        for a in reversed(range(lo,hi+1)):
            w=total+a*r
            if w<=room[k+a]:
                continue
            if a==0:
                if feasible(r+1,remaining,total,divisor,profile):
                    return True
                continue
            if h==1:
                arr=profile|profile<<r
            else:
                arr=[0]*(w+1)
                for j,(u,_) in enumerate(slots(h,a)):
                    for i,y in enumerate(profile):
                        if y:
                            b=i+j*r
                            arr[b]=max(arr[b],minkowski(h,u,y))
            if feasible(r+1,remaining-a,w,math.gcd(r,divisor),arr):
                return True
        return False
    return not feasible(1,n,0,0,1 if h==1 else [g])


@lru_cache(20000)
def one_height(h,c,e,g):
    """Support at each count for normalized lifts with L=1."""
    starter=g,0
    out=[multiply(h,starter,w) for w in slots(h,e)]
    for p in (3,2):
        if h%p or p*e>h or p==3 and h>36:
            continue
        options=[[multiply(h,starter,w) for w in by_quotient(h,e,p,True)]]
        if c>e:
            options.append([(2*s,2*t) for s,t in slots(h//p,e)])
        for j in range(e+1):
            out[j]=tuple(max(out[j][b],min(t[j][b] for t in options)) for b in (0,1))
    if 6<=2*e<=h and h%4==0 and h<=48:
        for k,u in enumerate(four_bounds(h,e)):
            value=multiply(h,starter,tuple(u))
            if c>e:
                inside=slots(h//2,e)[k]
                value=tuple(min(x,2*y) for x,y in zip(value,inside))
            out[k]=tuple(max(x,y) for x,y in zip(out[k],value))
    return out

@lru_cache(512)
def four_bounds(h,e):
    from itertools import product
    size=h//4
    # Try all patterns. Reduce by independently translating and negating
    # in C_4 and sorting in the elementary abelian group.
    best=[[h,h] for _ in range(e+1)]
    for a,b,c in product(range(size+1),repeat=3):
        d=e-a-b-c
        if not 0<=d<=size:
            continue
        x=(a,b,c,d)
        for klein in (True,False):
            if klein:
                if x!=tuple(sorted(x)) or x.count(0)>1:
                    continue
            else:
                if a+c==0 or b+d==0:
                    continue
                if any(x>tuple(x[(u+v*j)%4] for j in range(4))
                       for u in range(4) for v in (-1,1)):
                    continue
            # Pool the counts in the first pair of cells and last pair.
            def combine(j,k):
                return j^k if klein else (j+k)%4
            def counts(position):
                left,right=x[position:position+2]
                mat={}
                for t,U in enumerate(slots(size,left)):
                    for u,V in enumerate(slots(size,right)):
                        if klein:
                            residue=(position*(t%2))^((position+1)*(u%2))
                        else:
                            residue=(position*(t+u)+u)%4
                        key=(t+u,residue)
                        mat[key]=together(size,multiply(size,U,V),mat.get(key,(0,0)))
                return mat
            layers=[[(0,0)]*4 for i in range(e+1)]
            first,last=counts(0),counts(2)
            for (t,p),U in first.items():
                for (u,q),V in last.items():
                    dest=layers[t+u]
                    r=combine(p,q)
                    dest[r]=together(size,dest[r],multiply(size,U,V))
            other=counts(0)
            for pos in (2,3):
                rows={}
                for (i,z),U in other.items():
                    for r,V in enumerate(slots(size,x[pos])):
                        shift=(r%2)*pos if klein else r*pos%4
                        ix=(i+r,combine(z,shift))
                        rows[ix]=together(size,rows.get(ix,(0,0)),multiply(size,U,V))
                other=rows
            for k,points in enumerate(layers):
                for col in range(2):
                    independent=sum(other.get((k,j),(0,0))[col] for j in range(4))
                    best[k][col]=min(best[k][col],max(independent,sum(y[col] for y in points)))
    return best
