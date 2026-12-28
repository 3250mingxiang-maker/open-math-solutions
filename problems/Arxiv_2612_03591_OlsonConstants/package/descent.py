"""Produce finite certificates for intermediate orders.

A failure to find a certificate makes no assertion about the group.
The Python program audit_descent.py checks the certificates independently,
without compiling or trusting this search program or its C++ accelerator.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from collections import defaultdict
from ctypes import CDLL, POINTER, c_int
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse
import gzip
import json

from growth import cap, kernel, LOWER, small_profile
from intervals import cheap, endpoint
from descent_rows import seed
import descent_rows
from descent_fibres import normalized

HOME = Path(__file__).resolve().parent
Y = json.loads((HOME/'certificate.json').read_text())['inputs']
oracle = None


@lru_cache(None)
def divisors(n):
    return tuple(x for x in range(1,n+1) if n % x == 0)


def up(a,b):
    return (a+b-1)//b


def multiple(a,b):
    return up(a,b)*b


@lru_cache(None)
def lower(c,i):
    assert i <= c <= 96 and 0 <= i <= 6
    d = 1 << i
    if c == 96:
        y = small_profile(c)
    elif i == 0:
        y = max(Y[0][c],7 if c==3 else 0)
    else:
        y = min(row[c] for row in Y[1:i+1])
    return multiple(max(y, (c-i+1)*d, LOWER[c]),d)


def fit(h,i):
    return min(cap(h),h//2-int(i == 0 and h%2 == 0))


def signed(c,i):
    d = 1 << i
    return (1 + 2*up(c-i,d))*d


@lru_cache(32768)
def kernels(N,E,c,i):
    d = 1 << i
    x = signed(c,i)
    groups = []
    for h in divisors(N):
        if h%d or 3*h>N:
            continue
        q = N//h
        a = fit(h,i)
        count = max(3,up(x,h),1+up(2*(c-a),h))
        count += int(q%2 == 1 and count%2 == 0)
        L = max(1,up(c-a,h)) if E%q == 0 else N+1
        if 2*L >= q:
            L = N+1
        groups.append((h,count,L))
    return tuple(groups)


@lru_cache(100000)
def second(N,c,i):
    x=signed(c,i)
    d=1<<i
    gain=up(3*x,2)
    for b in divisors(N):
        if b%d or 7*b>=gain:
            continue
        a=fit(b,i)
        if a<i:
            continue
        centre=min(b,d*(1+2*(a-i)))
        if 4*b+centre>=x:
            gain=min(gain,7*b)
        if 6*b+centre>=x:
            gain=min(gain,10*b)
    assert 5*gain>=7*x
    return gain


def loss(N,c,i,U,groups,R,state):
    args = []
    for h,t,L in groups:
        args.extend((h,t,max(L,up(R,h)),max(1,c-fit(h,i))))
    assert oracle is not None
    past=[state[r]-U for r in range(c+1,max(state)+1)] if i==0 else []
    return oracle(N,c,1<<i,signed(c,i),second(N,c,i),U,len(groups),
                  (c_int*len(args))(*args),len(past),(c_int*len(past))(*past))


@lru_cache(None)
def aperiodic(n):
    if n == 0:
        return 1
    count = 1
    best = 0
    for t in range(n,0,-1):
        count += max(1,up(count*(t+1-count),t))
        best = max(best,count+aperiodic(t-1)-1)
    return best


@lru_cache(32768)
def rows(h,L,e,g):
    """Tuples of endpoint, support per layer, multiplicity per point."""
    n = up(e,L)
    if n < L+1:
        return ()
    need = max([h*(L//p)+p-1 for p in range(2,L+1)]+[0])
    if e-2 < need:
        return ()
    options = []
    penalty = int(h%2 == 0)
    r = n-penalty
    if g+r > h:
        options.append((L*L,h,g+r-h))
    else:
        options.append((L*L,max(g,r),1))
    pair = up(2*e,L)
    if L > 1 and e-4 >= need and pair >= h+2 and pair-2*penalty > h:
        options.append((L*L+L-1,h,pair-2*penalty-h))
    return tuple(options)


def centre(h,i,a):
    return max(kernel(h,a), (1<<i)*(a-i+1), 7*int(i == 0 and a == 3))


def ordered(e,a,g,i):
    return g+e*(e+1)//2+up(e*(3*(g-1)+int(i==0 and a in (1,2))),6)


@lru_cache(250000)
def column(c,h,L,i):
    R = h*L
    result = []
    for a in range(max(i,c-R), min(fit(h,i),c-1)+1):
        e = c-a
        g = centre(h,i,a)
        if g > h:
            continue
        height = e*(L+1)-cheap(e,h)
        gained = min(R, g+aperiodic(e-1)-1)
        for s in divisors(R):
            if s == 1 or 3*s > R:
                continue
            outside = max(1,c-s-min(a,cap(gcd(h,s))))
            gained = min(gained,s*(1+outside))
        total = max(ordered(e,a,g,i),ordered(e-1,a,g,i)+gained)
        tests = rows(h,L,e,g)
        if L==1 and h<=50:
            layer=normalized(h,e,g,a)
            total=max(total,sum(s for s,t in layer))
            start=1+max((j for j in range(1+e//2) if layer[j][1]<h),default=0)
            if start<=e//2:
                tests=(*tests,(start,h,2))
        if R<=2*c and cheap(e,h)>=L:
            start = seed(h,L,e,g)
            if start:
                tests = (*tests,(start,h,2))
        result.append((total,gained,h*(height+1),tests,e,g))
    return tuple(result)


@lru_cache(450000)
def shortage(h,L,e,g):
    """Upper bound on h(1+weight) minus the lifted support."""
    pad=0
    worst=0
    for j in range(e,0,-1):
        x=h*(L-(e-j)//h)
        if j<e and 2*max(j,g)<=x:
            a=min(j,g)
            base=(j*(j+1)//2+a*g-a*(a+1)//2)
            loss=j*x-2*h*(cheap(j,h)-j)-base
            worst=max(worst,pad+loss)
        need=max(g,j,min(2*j-2,g+aperiodic(j-1)-1))
        pad+=max(x-need,0)
    return h-g+max(worst,pad)



@lru_cache(250000)
def short_plan(h,L,e,g,budget):
    """At each sorted prefix j, decide how small its deficit must be.
    Account for the last proper prefix and the ensuing doubling."""
    t=[0]+[L-(e-j)//h for j in range(1,e+1)]
    v=[0]+[max(g,j,min(2*j-2,g+aperiodic(j-1)-1)) for j in range(1,e+1)]
    P=[g+j*(j+1)//2+up(j*(g-1),2) for j in range(e+1)]
    Q=[0]
    for j in range(1,e+1):
        Q.append(Q[-1]+max(j,g))
    post=[0]*(e+1)
    cut=[-10**6]*(e+1)
    z=h*L-e
    for j in range(e-1,-1,-1):
        post[j]=post[j+1]+max(0,h*t[j+1]-v[j+1])
    room=[budget-p for p in post]
    for J in range(1,e):
        if 2*max(J,g)>h*t[J]:
            continue
        jump=min(max(0,h*t[J+1]-v[J+1]),h*t[J+1]-P[J])
        tail=jump+post[J+1]
        top=J*t[J]-2*(cheap(J,h)-J)
        if h*(top+1)-P[J]+tail<=budget:
            continue
        for j in range(J+1):
            count=J-j
            add=count*t[J]-2*(cheap(count,h)-count)
            price=h*add-Q[J]+Q[j]+tail
            room[j]=min(room[j],budget-price)
    for j in range(e,-1,-1):
        cut[j]=(room[j]+P[j])//h-1
        if j<e:
            cut[j]=max(cut[j],cut[j+1]-t[j+1])
        if cut[j]>=cheap(z+j,h)-cheap(z,h):
            return None
    return tuple(room),tuple(cut)


def nowrap(h,L,e,g,q,U):
    budget=q*h-U-1
    if budget<0:
        return False
    plan=short_plan(h,L,e,g,budget)
    if not plan:
        return True
    if L>38 or h>110 or e*L>2100 or (h*L>2*e+8 and L>5):
        return False
    return descent_rows.prefix(h,L,e,g,q,*plan)

def upper_height(N,c,h,i,state,e,B,kind):
    """Upper bound on W at the start of restoration if it fails."""
    m=max(state)
    q=N//h
    free=fit(h,i)+e
    stop=-1 if B<=terminal(m,h,i,kind) else 2*(N+B)
    for j in range(m,c-1,-1):
        intercept=1-2*B
        floor=cheap(max(j-fit(h,i),0),h)+intercept
        offset=cheap(max(j-free,0),h)+intercept
        if j<m:
            room=min(q//2-1,state[j+1]//(2*h))
            if floor<=room:
                stop=max(stop,room-offset)
        bound=min(q-1,state[j]//h)
        stop=min(stop,bound-offset) if floor<=bound else -1
    return stop


@lru_cache(64000)
def buffers(c,m,h,i,e,g,floor):
    """Bounds on the lifted size and the contribution of the two ends."""
    d=1<<i
    caps=fit(h,i)
    out=[]
    for j in range(c,m+1):
        A=min(j-e,caps)
        more=cheap(j-e-A,h)
        # When the kernel count is less than A, the width is larger by
        # at least one. This buys at least h in the disjointness test.
        sides=min(2*centre(h,i,A),h+2*g)
        bound=max(floor+h*more,ordered(j-A,0,d,1))
        out.extend((sides,bound))
    return tuple(out)


def necessary(N,U,c,h,L,i,state,kind):
    """Loss lower bound under the specified normalized lift."""
    answer=N+1
    for size,increase,V,options,e,g in column(c,h,L,i):
        top=V//h-1
        bottom=L+cheap(e-1,h)
        first=0
        for B,z,reps in options:
            full=z==h and reps>=2
            if full or z*(N//h)>U:
                top=min(top,min(N//h-int(full),U//z)+2*B-1)
            if full and (not first or B<first):
                first=B
        if first and N<=1050 and h*L<=2*c:
            top=min(top,upper_height(N,c,h,i,state,e,first,kind))
        if top>=N//h and (shortage(h,L,e,g)<N-U or
                N<=760 and h*L<=2*c+8 and nowrap(h,L,e,g,N//h,U)):
            top=N//h-1
        gap=min(e,2)*max(0,h-(1<<(c-e)))
        bound=N+1
        crude=max(0,increase-max(0,h*(top+1)-N),U-h*(top+1-L)+gap)
        if (N<=1050 and 1<=L<=(38 if h==1 else 16) and h<=110 and h*L<=2*c+8 and
                bottom<=top and U-h*(top+1-L)+gap<answer):
            m=max(state)
            target=min(answer-1,2*c if h!=1 else (3*c+3)//2)
            low=max(bottom,L-1+up(U+gap-target,h))
            need=max(size-U,increase-target)
            if need>0:
                low=max(low,N//h-1+up(need,h))
            if low<=top:
                bound=max(crude,target+1)
                margin=buffers(c,m,h,i,e,g,max(size,U-target+(1<<i)))
                top=descent_rows.height_cut(h,L,e,g,N//h,U,top,c,m,fit(h,i),terminal(m,h,i,kind),tuple(state[j] for j in range(c,m+1)),low,margin)
        debt=max(0,h*(top+1)-N)
        if bottom<=top and size<=U+debt:
            bound=min(bound,max(0,increase-debt,U-h*(top+1-L)+gap))
        answer=min(answer,bound)
        if not answer:
            break
    return answer


@lru_cache(100000)
def rectangle(c,h,i,L):
    """An upper bound on the lower endpoint of a doubly covered interval."""
    lo = max(i,c-h*L)
    hi = min(c-1,fit(h,i))
    if lo > hi:
        return None

    def one(e,g):
        return seed(h,L,e,g) if g<=h and cheap(e,h)>=L else None

    generic = one(c-hi,min(centre(h,i,a) for a in range(lo,hi+1)))
    opts = []
    for a in range(lo,hi+1):
        e = c-a
        g = centre(h,i,a)
        if g>h:
            continue
        b = one(e,g)
        alt = [t for t,z,k in rows(h,L,e,g) if z==h and k>=2]
        b = min(alt+([b] if b else []),default=None)
        if b is None:
            return generic
        opts.append(b)
    if not opts:
        return generic
    return min(max(opts),generic) if generic else max(opts)


def case_of(m,N,B,E):
    if B<=m*m//2+1:
        return 1
    if N%2==1 and N<=m*(m+1)//2-2:
        if E<N or m%5!=2 or N!=m*(m+1)//2-3:
            return 0
    return -1


@lru_cache(100000)
def terminal(m,h,i,case):
    case,N,U=case
    if m<20 or case<0 or fit(h,i)>=m:
        return 0
    lo,hi = 0,81
    while hi-lo>1:
        B = (lo+hi)//2
        budget=min(U//h,N//h-1) if N else None
        def passes(a):
            if endpoint(m,h,a,B,case,budget):
                return True
            # At exact size, a whole number of full rows allows
            # the next height as the reference in the omissions bound.
            if budget is not None and h in (3,5) and h==2*a+1 and not (m-a)%h:
                r=(m-a)//h
                J=budget+2*B-1-cheap(m-a,h)
                if 0<=J<r:
                    for t in range(1,r):
                        lost=J//(r+1-t)
                        if lost<h and cheap(h*t-lost,h)-1>=r+J:
                            return True
            return False
        if all(passes(j) for j in range(i,fit(h,i)+1)):
            lo=B
        else:
            hi=B
    return lo


def allowed(m,N,h,i,c,state,case):
    q = N//h
    a = fit(h,i)
    end = terminal(m,h,i,case)
    for j in range(m,c-1,-1):
        w = cheap(max(j-a,0),h)
        if j<m:
            need = min(q//2,state[j+1]//(2*h)+1)
            end = min(end,(w+1-need)//2)
        end = max(end,(w-min(q-1,state[j]//h))//2)
    return end


@lru_cache(300000)
def with_rows(c,h,i,L,permitted):
    old=rectangle(c,h,i,L)
    if old and old<=permitted:
        return old
    bound=min(permitted,max(4,2*c//h))
    needed=0
    for a in range(max(i,c-L*h),min(c-1,fit(h,i))+1):
        n=c-a
        g=centre(h,i,a)
        if g>h:
            continue
        first=seed(h,L,n,g) if cheap(n,h)>=L else None
        candidates=[v for v,w,r in rows(h,L,n,g) if w==h and r>=2]
        if candidates:
            first=min(candidates+([first] if first else []))
        if not first or first>bound:
            first=descent_rows.layers(h,L,n,g,bound)
            if not first:
                return old
        needed=max(needed,first)
    return needed or old


def covers(m,N,i,c,G,state,case):
    out = {}
    for h,t,start in G:
        if start*h>2*c:
            continue
        permissible = allowed(m,N,h,i,c,state,case)
        if permissible<=0:
            continue
        def check(L):
            if N>1680 or c>48:
                return rectangle(c,h,i,L)
            return with_rows(c,h,i,L,permissible)
        lo = start-1
        hi = min(2*c//h,(N//h-1)//2)
        while lo<hi:
            L = (lo+hi+1)//2
            B = check(L)
            if B and B<=permissible:
                lo = L
            else:
                hi = L-1
        if lo>=start:
            out[h]=(lo,check(lo))
    return out


def options(N,U,c,i,G,covered,state,kind):
    """Each pair (R,d) is a breakpoint. For a requested lift cutoff R,
    every smaller lift not excluded geometrically must cost at least the
    minimum d *before* that breakpoint."""
    rows0=[]
    sentinel=N
    for h,t,start in G:
        low = max(start,1+covered.get(h,(0,0))[0])
        for L in range(low,(N//h-1)//2+1):
            R=h*L
            if R>=sentinel:
                break
            if R>=5*c:
                sentinel=R
                break
            d=necessary(N,U,c,h,L,i,state,kind)
            if d==0:
                sentinel=R
                break
            if d<=3*c:
                rows0.append((R,d))
    keep=N+1
    pairs=[]
    for R,d in sorted(rows0):
        if R>=sentinel:
            break
        if d<keep:
            keep=d
            pairs.append((R,keep))
    return pairs+[(sentinel,0)]


def propose(m,N,E,i,c,state,case):
    U=state[c]
    d=1<<i
    G=kernels(N,E,c,i)
    best=loss(N,c,i,U,G,1,state)
    chosen=1
    spectral=best
    if min(U-2*d,N-U+2*d)<=best:
        return [best,chosen], ()
    if N<=1050 and loss(N,c,i,U,G,N,state)<=best:
        return [best,chosen], ()
    proofs=covers(m,N,i,c,G,state,case)
    menu=options(N,U,c,i,G,proofs,state,case)
    for j in range(len(menu)-1,-1,-1):
        R=menu[j][0]
        bound=menu[j-1][1] if j else N+1
        if bound<=best:
            continue
        alt=loss(N,c,i,U,G,R,state)
        use=min(multiple(bound,d),alt)
        if use>best:
            best=use
            chosen=R
            spectral=alt
        if alt<=best:
            break
    gates=tuple((c,h,i,L,t) for h,(L,t) in proofs.items()
                if any(H==h and start*h<chosen for H,_,start in G))
    return ([best,chosen] if best==spectral else [best,chosen,spectral]), gates


def excluded(N,c,i,U):
    return (N<signed(c,i) or U<lower(c,i) or
            (N<=128 and U<small_profile(c)))


def possible(N,m,E,i,B,proper):
    d = 1<<i
    for h in reversed(divisors(N)):
        if h%d or (proper and h==N):
            continue
        U = min(h,B//d*d)
        if not excluded(h,m,i,U):
            yield (h,m,gcd(h,E),i,U)


@lru_cache(None)
def node(N,m,E,i,B,bonus=0):
    """Assume the given set generates the whole group of order N."""
    state={m:B}
    steps=[]
    children=[]
    hints=set()
    case=(case_of(m,N,B,E),N,B) if N<=1050 else (case_of(m,N,B,E),0,0)
    c=m
    while not excluded(N,c,i,state[c]):
        if c<=i+1:
            return None
        if 2*lower(c-1,i)<=state[c]:
            for sub in possible(N,c-1,E,i,state[c]//2,True):
                if node(*sub) is None:
                    return None
                children.append(sub)
        if bonus and m-c<(4 if bonus==32 else 5):
            assert not i and B==N
            next_size=N+2-min(bonus,2**(m-c+2))
            step,out=[state[c]-next_size,0],()
        else:
            step,out=propose(m,N,E,i,c,state,case)
        steps.append(step)
        delta=step[0]
        hints.update(out)
        state[c-1]=state[c]-delta
        c-=1
    return steps,children,hints


def roots(N,m,E):
    for i in range(7):
        yield from possible(N,m,E,i,N,False)


def prove(N,m,E):
    assert 26<=m<=96 and 128*(m-6)>N and N%E==0
    return all(node(*key) is not None for key in roots(N,m,E))



def boosted_roots(N,m,E,bonus):
    for key in roots(N,m,E):
        if key[0]==N and key[3]==0 and bonus:
            yield (*key,bonus)
        else:
            yield key


def prove_launch(N,m,E,bonus):
    assert 26<=m<=96 and 128*(m-6)>N and N%E==0
    assert bonus in (32,49,52,54)
    return all(node(*key) is not None for key in boosted_roots(N,m,E,bonus))


def needed(entry,m,E):
    return not any(u<=m and e%E==0 for u,e in entry)


def collect(first,last):
    data=json.loads((HOME/'projection.json').read_text())
    pending=defaultdict(lambda:defaultdict(set))
    for g,m,proof in data['proof']:
        N=prod(g)
        if not proof and first<=N<=last:
            pending[N][m].add(g[-1])
    claims=[]
    conditional=[]
    unfinished=[]
    for index,N in enumerate(sorted(pending,reverse=True)):
        tasks=pending[N]
        entry=[]
        for m in sorted(tasks):
            exps=sorted(tasks[m],reverse=True)
            if prove(N,m,N):
                entry.append([m,N])
                break
            for E in dict.fromkeys([lcm(*exps)]+exps):
                if needed(entry,m,E) and prove(N,m,E):
                    entry.append([m,E])
        claims.extend([N,m,E] for m,E in entry)
        for m in sorted(tasks):
            exps=sorted((e for e in tasks[m] if needed(entry,m,e)),reverse=True)
            if exps and N<=550:
                for bonus in [32,49,52,54]:
                    for E in dict.fromkeys([lcm(*exps)]+exps):
                        if needed(entry,m,E) and prove_launch(N,m,E,bonus):
                            conditional.append([N,m,E,bonus])
                            entry.append([m,E])
                    exps=[e for e in exps if needed(entry,m,e)]
                    if not exps:
                        break
            if exps:
                unfinished.append(N)
                break
        if index%50==0:
            print('Processed',index+1,'order',N,'unresolved',len(unfinished),flush=True)
    return sorted(claims),sorted(conditional),unfinished


def certificate(claims,conditional):
    used={}
    boxes=set()

    def visit(key):
        if key in used:
            return
        proof=node(*key)
        assert proof is not None
        steps,children,gates=proof
        used[key]=steps
        boxes.update(gates)
        for sub in children:
            visit(sub)

    for claim in claims:
        for key in roots(*claim):
            visit(key)
    for claim in conditional:
        for key in boosted_roots(*claim):
            visit(key)
    paths=[[*key,used[key]] for key in sorted(used)]
    return dict(claims=claims,anchors=conditional,rectangles=sorted(boxes),paths=paths)


def main():
    global oracle
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,default=324)
    p.add_argument('--last',type=int,default=4557)
    p.add_argument('--output',type=Path,default=HOME/'descent.json.gz')
    args=p.parse_args()
    assert 324<=args.first<=args.last<=4557
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'loss.so'
        run(['g++','-std=c++17','-O3','-shared','-fPIC',
             str(HOME/'descent_loss.cpp'),str(HOME/'descent_rows.cpp'),'-o',str(lib)],check=True)
        code=CDLL(str(lib))
        descent_rows.setup(code)
        oracle=code.loss
        oracle.argtypes=7*[c_int]+[POINTER(c_int),c_int,POINTER(c_int)]
        oracle.restype=c_int
        claims,conditional,unfinished=collect(args.first,args.last)
        proof=certificate(claims,conditional)
    print('Orders still open',len(unfinished),'largest',max(unfinished,default=0))
    print('Claims',len(claims),'conditional',len(conditional),'chains',len(proof['paths']),
          'rectangles',len(proof['rectangles']))
    raw=(json.dumps(proof,separators=(',',':'))+'\n').encode()
    args.output.write_bytes(gzip.compress(raw,mtime=0) if args.output.suffix=='.gz' else raw)


if __name__=='__main__':
    main()
