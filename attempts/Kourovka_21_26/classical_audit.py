"""Independent replay of classical.json. Uses no code from this submission.

Trial division, cycle inventories on the block permutations, and a dynamic
count of unlabelled occupancies of eigenvalue pairs.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from copy import deepcopy
from fractions import Fraction as R
from functools import cache
from math import factorial, gcd, prod
from pathlib import Path
import json


@cache
def primes(n):
    assert n>=1
    out=[]
    for d in (2,3):
        if n%d==0:
            out.append(d)
            while n%d==0:
                n//=d
    j = 5
    while j*j<=n:
        for d in [j,j+2]:
            if n%d==0:
                out.append(d)
                while n%d==0:
                    n//=d
        j+=6
    if n!=1:
        out.append(n)
    return out


def part(n,p):
    assert n>0
    z=p
    while n%z==0:
        z*=p
    return z//p


def universe():
    for h in range(2,40):
        k = [7,5,4,3,2,1][sum(h>=a for a in (4,11,13,17,31))]
        yield "tail",(h,k)
        for q in range(2,1<<k):
            if len(primes(q))>1:
                continue
            r,=primes(q)
            f=1
            while r**f<q:
                f+=1
            assert r**f==q
            for s in "CB+-":
                if s=="C" and h==q==2:
                    continue
                if s=="B" and (h<3 or r==2):
                    continue
                if s in "+-" and h<4:
                    continue
                yield "small" if h<10 else "middle",(s,h,q,r,f)


def tail(h,k):
    q = 1<<k
    t = R(1,q)
    x = q+1
    y = (4*x)**(2*h)//4
    if h>=9:
        i = 4+sum(h>=a for a in (13,17,31,31,31))
        e = (h-(i+1)//2)//2
        assert 4*e<=2*h-i<4*e+4
        z = 2*x*t**e
        assert 2*z<=1
        a = 1
        for _ in range(2*h):
            a += a*z
        tax = 6*h*k*((a-1)**2+y*t**(h*i-(i*i+1)//2))
        b = t**(h*(h-1)//2)
        m = 1-tax-2*k*y*b*(1+3*b)
        assert m>0
        return [h,k,i,e,str(m)]
    inner = (2*x)**(2*h)//4
    rankloss = 2 if h<=3 else 4
    dim = 2*h*h + (h if h<=3 else -h)
    inv = R(1)/(1-t**2/(1-t*t)-t**h)
    Rmin = R((q-1)**h-4*rankloss*x**(h-1),q**h+1)
    sem = 6*h*k*inner*t**(4*h-rankloss)
    if h==2:
        sem += (2*x+1)**2*t**4+y*t**6
    else:
        sem += (h*x+1)**2*t**(2*h-1)+y*t**(4*h-4)
    drop = min(y,(64*q*(1+R(1,1<<(k//2)))**2)**h)
    sem += 2*(drop*t**(dim//2)+inner*k*t**(dim*2//3))
    if h==4:
        sem += 3*inner*t**14
    m = Rmin-inv*(8*(1+t)**(h+1)*sem+36*rankloss*k*(t**h+y*t**dim))
    assert m>0
    return [h,k,0,0,str(m)]


def compose(d,e):
    out = Counter()
    for i,x in d.items():
        for j,y in e.items():
            out[i+j]+=x*y
    return out


@cache
def inventory(b,p):
    """All permutations of p-th power 1 in the permutation Sylow, by cycles."""
    unit = Counter({0:1})
    if b<p:
        return unit
    a=1
    while a*p<=b:
        a*=p
    subtree = inventory(a//p,p)
    node = unit
    for _ in range(p):
        node = compose(node,subtree)
    node[a//p]+=(p-1)*part(factorial(a//p),p)**(p-1)
    return compose(node,inventory(b-a,p))


def rootblock(q,p,h,s):
    if p==2:
        ratio = 1 if part(q-1,2)>2 else -1
        rest = 1 if (s=="+" and ratio**h<0) or (s=="-" and ratio**h>0) else 0
        return h-rest,part(q-ratio,2),1,ratio
    for width in range(1,h+1):
        if q**width%p in (1,p-1):
            sign = 1 if q**width%p==1 else -1
            b = h//width
            if h%width==0 and s in "+-" and (q**h-(1 if s=="+" else -1))%p:
                b-=1
            return b,part(q**width-sign,p),width,sign
    return 0,1,1,1


def counts(s,h,p,b,c,e):
    # Fill all fixed blocks after selecting the cycles, quite separately
    # from the recursive rank calculation in the primary implementation.
    ans=Counter()
    for j,w in inventory(b,p).items():
        size = c*(2 if p==2 else 1)
        a = Counter({2*e*(p-1)*j:w*size**((p-1)*j)})
        leaf = Counter({0:1,2*e:p-1})
        if p==2 and s!="C":
            leaf[1] = c
        for _ in range(b-p*j):
            a=compose(a,leaf)
        ans+=a
    if p==2:
        for _ in range(2*(h-b)+(s=="B")):
            ans=compose(ans,Counter({0:1,1:1}))
    assert ans[0]==1
    return ans


def unitary(m,Q,sign):
    return prod(Q**i*(Q**(i+1)-sign**(i+1)) for i in range(m))


@cache
def sp(m,q):
    return prod(q**(2*j-1)*(q**(2*j)-1) for j in range(1,m+1))


def iso(n,q,kind):
    if n==0:
        return 1
    if kind==0:
        assert n%2==0
        return sp(n//2,q)
    if n%2:
        return 2*sp(n//2,q)
    return 2*sp(n//2-1,q)*q**(n//2-1)*(q**(n//2)-kind)


def exponent(n,kind):
    if not kind or n%2:
        return (n//2)**2
    return n//2*(n//2-1)


def pair_multiset(b,p,c,e):
    # key = sorted nonzero multiplicities. r0 counts empty orbit labels,
    # not unused blocks. At a fixed block, choose 1 or increment a label.
    t = (p-1)//(2*e)
    assert 2*e*t==p-1 or b==0
    scores=Counter()
    for j,w in inventory(b,p).items():
        state=Counter({(2*e*j,)*t if j else (): w*c**(j*(p-1))})
        for _ in range(b-j*p):
            new = state.copy()
            for v,z in state.items():
                r0 = t-len(v)
                if r0:
                    new[(1,)+v]+=r0*2*e*z
                for k,x in enumerate(v):
                    key = tuple(sorted(v[:k]+(x+1,)+v[k+1:]))
                    new[key]+=2*e*z
            state=new
        scores+=state
    assert scores.pop(())==1
    for key,w in sorted(scores.items()):
        z=prod(t-i for i in range(len(key)))//prod(factorial(m) for m in Counter(key).values())
        assert w%z==0
        yield key,w,w//z


def odd_rows(s,h,q,r,p,b,c,e,sign):
    kind = dict(C=0,B=1).get(s,1 if s=="+" else -1)
    for key,num,one in pair_multiset(b,p,c,e):
        moved = sum(key)*2*e
        n = 2*h+(s=="B")-moved
        m = iso(n,q,kind*sign**sum(key))
        C = m*prod(unitary(a,q**e,sign) for a in key)
        discount = 1 if r==2 and kind and n else 0
        top = part(C,r)
        if discount:
            top//=2
        if kind and n<2:
            C*=4 if r!=2 else 2
        yield num,one,C,top


def two_rows(s,h,q,r,b,c,sign,rank):
    n = h*2+(s=="B")
    kind = 0 if s=="C" else -1
    for i in range(1,h+1):
        if rank[i]:
            # Using minus type on either even-dimensional summand is
            # precisely the separate maximum over signs.
            x = iso(i,q,kind)*iso(n-i,q,kind)
            k = 2 if i*2==n else 1
            assert rank[i]%k==0
            yield rank[i]//k,k*x,part(x,r)
    if n%2:
        return
    out = 8 if kind else 2
    for mu,square in ((-1,1),(1,-1),(-1,-1)):
        # mu is the square class of the multiplier; square is a/mu.
        def base(sig,a):
            if square==1:
                return a if kind else 0
            torus = 2 if sig==sign*mu else 0
            return torus+(a if not kind else 0)
        choices = base(sign,c)
        num=0
        for j,w in inventory(b,2).items():
            num+=w*(2*c)**j*choices**(b-2*j)
        if h>b:
            num*=base(-sign,2)
        assert num%2==0
        if not num:
            continue
        x = iso(h,q*q,kind) if square==1 else unitary(h,q,sign*mu)
        yield num//2,out*x,part(x,r)


def torus(s,h,q,r,f,diagonal,outer):
    total = (q-1)**(h-1)*(q-1+2*(s=="-"))//diagonal
    blockers = []
    if f%r==0:
        v = r**(f//r)
        if s!="-" or r!=2:
            blockers.append((v-1)**(h-1)*(v-1+2*(s=="-")))
        if r==2 and s=="+":
            blockers.append((v-1)**(h-1)*(v+1))
    if r==2 and (s in "+-" or (s,h)==("C",2) and f%2):
        blockers.append((q-1)**(h-1))
    if (s,h,r)==("+",4,3):
        blockers.append((q-1)**2)
        if f%3==0:
            blockers.extend([(v-1)*(q-1)]*2)
    result = max(0,-((sum(blockers)-total)//outer))
    if r%2 and (s,h,q)!=("+",4,3):
        assert result>=2
    return result



def verify_row(s,h,q,r,f,split,breaks=None):
    n = 2*h+(s=="B")
    kind = {"B":1,"C":0,"+":1,"-":-1}[s]
    whole = iso(n,q,kind)
    D = whole//2 if s=="B" else whole
    d = gcd(4,q**h-kind) if s in "+-" else gcd(2,q-1)
    A = D*f
    exceptional = (s,h)==("+",4)
    if exceptional:
        A*=3
    if (s,h,r)==("C",2,2):
        A*=2
    S = whole//(d if s=="C" else 2*d)
    U = part(S,r)
    N = exponent(n,kind)
    assert U==q**N
    other=set(primes(A//S))
    for j in range(1,h+1):
        for a in [-1,1]:
            if j==h and s in "+-" and a!=kind:
                continue
            other.update(primes(q**j-a))
    other.discard(r)
    assert prod(part(A,p) for p in other)*part(A,r)==A
    weight = max(part(A,p)*part(S,p) for p in other)
    limit = max(part(A,p) for p in other)
    outer = part(A//S,r)
    cell = U*U*outer
    fullsum = side = R()
    for p in sorted(other):
        b,c,e,sign = rootblock(q,p,h,s)
        v = part(D,p)
        counts0 = counts(s,h,p,b,c,e)
        if not split:
            loss = sum(R(t**2,q**(i*(n-i)//2)) for i,t in counts0.items() if 0<i<h)
            loss += R(v*v, q**(h*h//2))
            side += loss/(p-1)
            if f%p==0:
                side += R(2*v*v,q**(N-((N+p-1)//p)))
            continue
        if p%2:
            rows = list(odd_rows(s,h,q,r,p,b,c,e,sign))
            assert sum(x[0] for x in rows)==sum(counts0.values())-1
        else:
            rows = [(num,num,x,j) for num,x,j in two_rows(s,h,q,r,b,c,sign,counts0)]
        assert sum(x[0] for x in rows)<v
        a0 = sum(num*one*x for num,one,x,j in rows)
        a1 = sum(num*one*j for num,one,x,j in rows)
        fullsum+=R(a0,whole*(p-1))
        side+=R(a1,U*(p-1))
        if f%p==0:
            z = r**(f//p)
            cap = iso(n,z,0 if s=="C" else -1)//(2 if s=="B" else 1)
            # Also checked on the projective points by the GAP audit.
            t = 52 if p==2 and s=="C" and h==2 and q==9 else v
            fullsum+=R(cap*t**2,S)
            side+=R(2*t**2,z**(N*(p-1)))
        if exceptional and p==3:
            z = (3 if f%3==0 else 1)*v**2
            fullsum+=R(2*z*q**14,S)
            side+=R(z*q**6,U)
        if breaks is not None:
            breaks[p]=(R(a0,whole*(p-1)),R(a1,p-1))
    if not split:
        return [s,h,q,str(1-side-R(6*weight,U))]
    j = torus(s,h,q,r,f,d,outer)
    tries = [(R(j*cell-6*max(weight,cell),S)-fullsum,"all")]
    if r==2:
        tries.append((1-side-R(4*limit,U),"side"))
    elif j>=2:
        tries.append((1-side-R(6*weight,cell),"side"))
    k = j-(2 if r==2 else 1)
    if k>0:
        tries.append((R(k*(cell-6*weight),S)-fullsum,"first"))
    best,way = max(tries,key=lambda x:x[0])
    return [s,h,q,j,cell,weight,limit,str(fullsum),str(side),way if best>0 else "local",str(best)]


@cache
def expected():
    d={"tail":[],"small":[],"middle":[]}
    for name,args in universe():
        row = tail(*args) if name=="tail" else verify_row(*args,name=="small")
        d[name].append(row)
    return d


def check(d):
    for k,val in expected().items():
        assert len(d[k])==len(val)
        for a,b in zip(d[k],val):
            assert a==b,(k,b[:3],a,b)
    assert d.keys()==expected().keys()
    assert all(R(r[-1])>0 for k in ["tail","middle"] for r in d[k])
    assert {tuple(x[:3]) for x in d["small"] if x[-2]=="local"}=={
        ("C",2,3),("C",3,2),("C",4,2),("B",3,3),("+",4,2),("+",4,3),("-",4,2),("-",5,2)}


def mutate(d):
    n=0
    for name in d:
        for i in {0,len(d[name])//2,len(d[name])-1}:
            for loss in (False,True):
                src = deepcopy(d)
                if loss:
                    src[name].pop(i)
                else:
                    src[name][i][-1]=str(R(src[name][i][-1])+R(1,10**60))
                try:
                    check(src)
                except AssertionError:
                    n+=1
                else:
                    raise RuntimeError("mutation not detected")
    return n



def binary_audit(h,b,symplectic):
    """Generate actual permutations of all binary vectors and take flags
    modulo the normalizer, with direct sorted rows for the flag labels."""
    import numpy as np
    m=2**h-1
    j=2**(2*h)
    V=range(j)
    low=(1<<b)-1

    def q(x):
        left,right=x&m,x>>h
        return (left&right ^ (left^right)&low).bit_count()%2

    def rot(x,i):
        p = 1<<i
        y = 1<<(h+i)
        return x&~(p|y) | (p if x&y else 0) | (y if bool(x&y)!=bool(x&p) else 0)

    def swap(x,i,k):
        shift=k-i
        a=((x>>shift)^x)&((1<<i)|(1<<(h+i)))
        return x^a^(a<<shift)

    rotations=[[rot(x,i) for x in V] for i in range(b)]
    gen = rotations+[[swap(swap(x,0,2),0,1) for x in V]]
    extension = gen+[[swap(x,i,i+1) for x in V] for i in range(b-1) if i!=2]
    extension.append([((x&m)<<h)^(x>>h) for x in V])
    if b<h:
        extension.append([x^((1<<b)|(1<<(b+h))) if bool(x&(1<<b))!=bool(x&(1<<(b+h))) else x
                          for x in V])
    for f in extension:
        assert set(f)==set(V) and all(q(x)==q(f[x]) for x in V)
    full = [np.arange(j,dtype=np.int32)]
    seen = {full[0].tobytes()}
    for x in full:
        for g in gen:
            z=x[g]
            if z.tobytes() not in seen:
                full.append(z)
                seen.add(z.tobytes())
    assert len(full)==3**(b+1)
    # Use all of P (discard identity), plus some more normalizer elements.
    # Test the maps on generators, so orbit reduction is checked explicitly.
    neighbors=[]
    for f in extension:
        z=np.asarray(f,dtype=np.int32)
        inv=np.argsort(z)
        assert all(z[np.asarray(g)[inv]].tobytes() in seen for g in gen)
        neighbors.append(z)
    p=np.array([x for x in full[1:] if np.all(x[x[x]]==V)],dtype=np.int32)
    F=np.sum(p==np.arange(j),axis=1)
    g=np.array([h-next(a for a in range(h) if 4**a==v) for v in F],dtype=np.int64)
    # Values encoded separately as moved norm and the two projections.
    tag=np.zeros_like(p,dtype=np.int64)
    for v in V:
        j0 = (v&m)<<(h)
        k0 = v>>h
        w = p[:,v]
        z = p[np.arange(len(p)),w]
        norm = np.array([((j0&int(a))^(k0&int(a))).bit_count()%2 for a in w])
        tag[:,v]=4*norm+2*(w==v)+(z==(v^w))
    depth = 1 if symplectic else h-2
    steps=Counter()
    def reps(previous,acting):
        pool = set(V)-previous
        pool = {v for v in pool if symplectic or all(q(v^w)==0 for w in previous)}
        while pool:
            v=min(pool)
            to_visit=[v]
            pool.remove(v)
            for a in to_visit:
                for x in [a^w for w in previous]+[int(t[a]) for t in acting]:
                    if x in pool:
                        pool.remove(x)
                        to_visit.append(x)
            yield v
    def descend(previous,acting,keys,wt):
        d=len(keys)
        if d==depth:
            # Sort keys lexicographically. Each equal-key run has a
            # common weight. Accumulate its square using Python integers.
            allcols=[g,*[x for block in keys for x in block]]
            idx=np.lexsort(allcols)
            arr=np.asarray(allcols)[:,idx]
            starts=[0]+list(np.flatnonzero(np.any(arr[:,1:]!=arr[:,:-1],axis=0))+1)
            v=sum((int(e)-int(i))**2*int(wt[idx[i]]) for i,e in zip(starts,starts[1:]+[len(g)]))
            steps[d]+=1
            return v
        worst=0
        for v in reps(previous,acting):
            extra={v^a for a in previous}
            flags=np.sort(tag[:,list(extra)],axis=1).T
            now=wt
            if d==0:
                E=(h-g)*(h-g-1+int(symplectic))+g*(g-1)//2
                E=np.where(tag[:,v]>=4,E+1-g,E)
                assert 0<=min(E) and max(E)<=20
                now=1<<E
            sub=[f for f in acting if int(f[v]) in extra]
            worst=max(worst,descend(previous|extra,sub,keys+[flags],now))
        return worst
    ans=descend({0},neighbors,[],None)
    # The primary calculation sets each occupied anisotropic coordinate
    # of the first vector equal to 1. Count those choices by the support.
    ct=sum(1 for v in V if v and not (v>>h)&low and (symplectic or not q(v)))
    for row in range(1,depth):
        a=h-row
        ct*=2**(2*a-1)-2**(a-1)-1
    print("Flag audit",h,b,"representatives",steps[depth],"maximum",ans)
    return [len(p),ct,ans,2**(1+h*(h-1+int(symplectic)))]


def numbers(log,prefix):
    import re
    z = [s[len(prefix):] for s in log.splitlines() if s.startswith(prefix)]
    assert z
    return [list(map(int,re.findall(r"\d+",x))) for x in z]


@cache
def extras():
    x=[]
    for s,h,b in (("C",4,4),("-",4,3),("-",5,5)):
        q={}
        verify_row(s,h,2,2,1,True,q)
        tax=sum(t[1] for p,t in q.items() if p>3)
        row=binary_audit(h,b,s=="C")
        net=R(row[3]-row[2],2)-tax
        assert net>6*3**(b+1)
        x.append([s,h,b,*row,str(tax),str(net)])
    return x


def local_check(d,gl,al):
    assert d["moments"]==extras()
    primary=numbers(gl,"Full colors ")
    independent=numbers(al,"Inner method ")
    assert len(primary)==len(independent)==2
    for i in range(2):
        order,w,dc,reg,good,lo,hi,peak,left,total,sq=independent[i]
        k=[1,3][i]
        assert good%k==0 and order==[1451520,174182400][i]
        assert [dc,reg,good]==[[256,212,212],[3376,2808,2760]][i]
        p=part(k*order,3)
        u=part(order,2)
        assert order==w*p*u//k
        assert primary[i]==[order,order*k*(1+i),u,p,[256,1216][i],
                             good//k,order//u,w,lo,hi,peak,left,total,sq]
        assert total==good*order//u
        breaks={}
        verify_row(["C","+"][i],3+i,2,2,1,True,breaks)
        loss=sum(v[1] for a,v in breaks.items() if a>3)
        assert loss==[14,326][i] and lo-loss>6*max(peak,25)
    freq,=numbers(al,"Line stabilizers ")
    assert d["b3"][2]==[[2**j,z] for j,z in enumerate(freq)]
    assert sum(v*2**(20-j) for j,v in enumerate(freq))==9170703360
    assert d["b3"][0]==sum(a*b for a,b in d["b3"][1])==28431
    fi,=numbers(al,"Frames by orbit size ")
    assert d["b3"][1]==[[2**j,z] for j,z in enumerate(fi)]
    assert numbers(al,"C2(9) involutions ")==[[115,52]]
    tax={}
    row=verify_row("B",3,3,3,1,True,tax)
    S=4585351680
    odd=S*sum(t[0] for p,t in tax.items() if p>3)
    bad=S-freq[0]*2**19
    test=(row[3]-1)*(row[4]-6*row[5])-bad-odd
    assert test>0 and d["margin"]==list(map(str,(bad,odd,test)))


def audit_local():
    d=json.loads(Path("classical_local.json").read_text(encoding="utf-8"))
    gl=Path("classical_flags.log").read_text(encoding="utf-8")
    al=Path("audit_classical.log").read_text(encoding="utf-8")
    local_check(d,gl,al)
    count=0
    for i in range(8):
        x=deepcopy(d)
        if i<3:
            x["moments"][i][5]-=1
        elif i==3:
            x["b3"][2].pop()
        elif i==4:
            x["margin"][2]="0"
        a=gl.replace("2592","2593") if i==5 else gl
        b=al.replace("6756","6757") if i==6 else al.replace("372","371") if i==7 else al
        try:
            local_check(x,a,b)
        except AssertionError:
            count+=1
        else:
            raise RuntimeError("undetected local mutation")
    print("Group and flag checks agree. Rejected",count,"local mutations")



def main():
    cert = json.loads(Path("classical.json").read_text(encoding="utf-8"))
    check(cert)
    print("Independent rows",[(k,len(v)) for k,v in expected().items()])
    print("Rejected",mutate(cert),"arithmetic mutations")
    audit_local()


if __name__=="__main__":
    main()
