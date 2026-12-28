"""Alternating powers and arbitrary outer actions in solution.md §38.

All permutations are tuples of images, composed right to left. No external
group packages are used here. The independent GAP replay computes cosets
directly, and the independent arithmetic checker uses a different formula
for the element counts in small Sylow subgroups.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial as fact, prod
from pathlib import Path
import json


def prime(p):
    a=2
    while a*a<=p:
        if p%a==0:
            return False
        a+=1
    return p>=2


def syl_order(n,p):
    order=1
    while n>=p:
        n//=p
        order*=p**n
    return order


def convolution(a,b):
    values=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            values[i+j]+=x*y
    return values


@lru_cache(None)
def polynomial(n,p):
    # Count all elements of order dividing p by their number of p-cycles.
    if n<p:
        return (1,)
    q=1
    while q*p<=n:
        q*=p
    if q<n:
        result=convolution(polynomial(q,p),polynomial(n-q,p))
    else:
        result=[1]
        for _ in range(p):
            result=convolution(result,polynomial(n//p,p))
        if n==p:
            result.append(0)
        result[n//p]+=(p-1)*p**(n//p-1)
    assert len(result)==1+n//p and result[0]==1
    assert sum(result)<=syl_order(n,p)
    return tuple(result)


def loss(n,p):
    m=n//p
    value=F(0)
    for j,number in enumerate(polynomial(n,p)):
        if j:
            count=number**2
            if p==2 and j>=2:
                # The pairs of pure products of bottom transpositions are
                # already covered by the single transposition test.
                count-=comb(m,j)**2
            assert count>=0
            value+=F(count*p**j*fact(j)*fact(n-p*j),(p-1)*fact(n))
    return value


def forest(n):
    # A right translate of a binary forest modulo all internal swaps
    # is recorded as a tuple of leaf names. One canonical word per tree
    # is obtained by putting the smaller minimum on the left at each join.
    sizes=[2**j for j in range(n.bit_length()-1,-1,-1) if (n>>j)&1]
    edges=[]
    def words(items,sizes):
        if not sizes:
            yield ()
        elif sizes[0]<len(items):
            for sub in combinations(items,sizes[0]):
                remainder=tuple(sorted(set(items)-set(sub)))
                for u,v in product(words(sub,sizes[:1]),words(remainder,sizes[1:])):
                    yield u+v
        elif len(items)==1:
            yield items
        else:
            k=len(items)//2
            for part in combinations(items[1:],k-1):
                left=(items[0],)+part
                right=tuple(sorted(set(items)-set(left)))
                for u,v in product(words(left,[k]),words(right,[k])):
                    yield u+v
    def tree(start,size,record):
        if size==1:
            return
        k=size//2
        tree(start,k,record)
        tree(start+k,k,False)
        edges.append((start,start+k,start+size))
        if record:
            swap=list(range(n))
            swap[start:start+size]=swap[start+k:start+size]+swap[start:start+k]
            generators.append(tuple(swap))
    generators=[]
    i=0
    for t in sizes:
        tree(i,t,True)
        i+=t
    D=syl_order(n,2)
    assert D==2**len(edges)
    points=set(words(tuple(range(n)),sizes))
    assert len(points)*D==fact(n)
    hist=Counter()
    while points:
        queue=[points.pop()]
        for w in queue:
            for g in generators:
                x=[g[i] for i in w]
                for a,b,c in edges:
                    if x[a]>x[b]:
                        x[a:c]=x[b:c]+x[a:b]
                z=tuple(x)
                if z in points:
                    queue.append(z)
                    points.remove(z)
        assert D%len(queue)==0
        hist[D//len(queue)]+=1
    assert sum(D**2//k*v for k,v in hist.items())==fact(n)
    return sorted(hist.items())


def primes_below(n):
    return [p for p in range(3,n+1,2) if prime(p)]


def finite(n,count):
    d=syl_order(n,2)
    w=max(syl_order(n,p) for p in primes_below(n))
    free=1-loss(n,2) if count is None else F(count*d**2,fact(n))
    odd=sum(loss(n,p) for p in primes_below(n))
    t=F(2*d**2,fact(n))
    k=F(2*w*w,d*d)
    slack=(free-t)*(1-k)-odd
    assert free>t and 0<k<1 and slack>0
    return [n,d,w,str(free),str(odd),str(slack)]


def term(p,m,j):
    return F((p-1)**(2*j-1)*comb(m+j-1,j)**2*p**j*fact(j)*fact(p*(m-j)),fact(p*m))


def tail(n):
    table=[]
    bound=F(0)
    for p in [2]+primes_below(n):
        m=n//p
        partial=sum(term(p,m,j) for j in range(1,m+1))
        ratio=F(16*(p-1)**2*p*(m+2),(p*(m+1)+1)**p)
        assert 0<ratio<1
        rest=term(p,m+1,m+1)/(1-ratio)
        table.append([p,m,str(partial),str(ratio),str(rest)])
        bound+=partial+rest
    bound+=F(4,fact(n-1))
    assert n==48 and 32*2<49**(49-3)
    sigma=F(2*4**n,fact(n))
    rho=2*(n+1)**2*F(3,4)**n
    assert bound<F(73,100) and sigma<F(1,100) and rho<F(1,100)
    return dict(table=table,loss=str(bound),two=str(sigma),color=str(rho))


def mul(g,h):
    return tuple(g[j] for j in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def even(g):
    return sum(x>y for i,x in enumerate(g) for y in g[i+1:])%2==0


def generated(n,generators):
    one=tuple(range(n))
    values=[one]
    seen={one}
    for a in values:
        for b in generators:
            c=mul(b,a)
            if c not in seen:
                seen.add(c)
                values.append(c)
    return values


def blockshift(n,width,p):
    return tuple((i+width)%(p*width) if i<p*width else i for i in range(n))


def three(n):
    # For p=3 count actual odd colors in every odd test on the even
    # 2-Sylow U. Reducing left and right independently uses P\A_n/U.
    assert n in [8,9]
    D=generated(n,[blockshift(n,k,2) for k in [1,2,4]])
    U=[d for d in D if even(d)]
    c=blockshift(n,1,3)
    e=tuple(c[i-3]+3 if i>=3 else i for i in range(n))
    P=generated(n,[c,e] if n==8 else [c,blockshift(n,3,3)])
    assert (len(D),len(U),len(P))==(128,64,syl_order(n,3))
    A={w for w in permutations(range(n)) if even(w)}
    assert 2*len(A)==fact(n)
    def cells(H):
        left=set(A)
        while left:
            g=left.pop()
            cell={mul(a,z) for z in (mul(g,b) for b in H) for a in P}
            assert g in cell and len(cell)==1+len(left&cell)
            left-=cell
            yield cell
    reps=[min(t) for t in cells(U)]
    assert len(reps)==35
    labels={}
    spectrum=Counter()
    for i,t in enumerate(cells(P)):
        assert len(P)**2%len(t)==0
        spectrum[len(P)**2//len(t)]+=1
        labels.update(dict.fromkeys(t,i if len(t)==len(P)**2 else -1))
    assert len(labels)==len(A)
    allowed=Counter()
    for g,h in product(reps,repeat=2):
        right=inverse(h)
        counts=Counter(labels[mul(g,mul(v,right))] for v in U)
        bad=counts.pop(-1,0)
        largest=max(counts.values(),default=0)
        allowed[bad,largest]+=1
    assert sum(allowed.values())==35**2
    return dict(cells=sorted(spectrum.items()),tests=sum(allowed.values()),
                bad=max(a for a,b in allowed),largest=max(b for a,b in allowed),
                together=max(a+b for a,b in allowed),histogram=sorted(allowed.items()))


def higher(n,p):
    # Every subgroup at 5 or 7 is cyclic. Its normalizer in U has size
    # equal to the loss in the compatible case. The kernel fixes its
    # support pointwise since U has order prime to p.
    D=generated(n,[blockshift(n,k,2) for k in [1,2,4]])
    U=[d for d in D if even(d)]
    pts=tuple(range(n))
    orders=Counter()
    for support in combinations(pts,p):
        S=set(support)
        stabilizer=[g for g in U if all(g[i] in S for i in support)]
        for tail in permutations(support[1:]):
            w=(support[0],)+tail
            if tail[0]!=support[1]:
                continue
            assert len(w)==p
            m=0
            for g in stabilizer:
                shift=w.index(g[w[0]])
                step=w.index(g[w[1]])-shift
                if all(g[w[i]]==w[(shift+i*step)%p] for i in range(2,p)):
                    m+=1
            orders[m]+=1
    assert sum(orders.values())==comb(n,p)*fact(p-2)
    return sorted(orders.items())


def small(n):
    a=three(n)
    c={str(p):higher(n,p) for p in [5,7]}
    b=sum(row[-1][0] for row in c.values())
    assert a["together"]+b<64 and a["bad"]+b+7<64
    return dict(three=a,cyclic=c)


def forests_arbitrary(rows,short):
    entries=[(F(fact(n),d*d)*(F(b)-F(o)),n) for n,d,w,b,o,_ in rows]
    # For n=9 use the exact number of regular 3-cells, already computed.
    good=dict(short["9"]["three"]["cells"])[1]*81**2
    size=fact(9)//2
    M=11*(128**2//2)-(size-good)-sum(loss(9,p)*size for p in [5,7])
    entries.append((M/(128**2//2),9))
    assert min(entries)[0]>6
    t=F(1,4)
    ratio=4+F(5,3)+t/(1-t*t)/(1-(3*t*t)**2)
    assert ratio<6 and M==52732
    t=F(9,20)
    k=20+20*t*t/(1-t*t)/(1-(3*t*t)**2)
    assert k<31
    return dict(nine=int(M),smallest=str(min(entries)[0]),
                per_color=str(ratio),eight=str(k))


def main():
    hist={str(n):forest(n) for n in [7,9,10,12]}
    counts={int(n):dict(h)[1] for n,h in hist.items()}
    assert counts[9]==11
    rows=[finite(i,counts.get(i)) for i in range(7,48) if i not in [8,9]]
    extra=tail(48)
    print("D-cell counts",counts,"uniform rows",len(rows),
          "minimum slack",min((F(w[-1]),w[0]) for w in rows))
    print("Tail below 73/100",F(extra["loss"])<F(73,100))
    short={str(n):small(n) for n in [8,9]}
    for n,s in short.items():
        print("A"+n,"on one side",[(k,v) for k,v in s["three"].items() if k!="histogram"],
              "cyclic maxima",[a[-1][0] for a in s["cyclic"].values()])
    data=dict(forests=hist,rows=rows,tail=extra,short=short,
              independent=forests_arbitrary(rows,short))
    print("Arbitrary permutation groups",data["independent"])
    Path("alternating.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
