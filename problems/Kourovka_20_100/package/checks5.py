"""Independent checks of the walk and repair operations. Small finite tests,
not a verification of the probabilistic existence arguments."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, isqrt
from random import Random
from audit_round2 import read
from central_verify import elementary

def odd_centers():
    # The alternative 2r+epsilon=d in (16) includes odd d.
    # Use a separate product recurrence with the old coefficient in-place.
    from center_holes import g
    small=g.primorial(16384)
    E=[g.mpz(1)]
    count=0
    for d in range(1,6145):
        E.append(g.mpz(0))
        for j in range(d,0,-1): E[j]+=d*E[j-1]
        if d<=2048 or d%2==0:continue
        j=d//2
        r=g.gcd(E[j],E[j+1])
        while r>1:
            h=g.gcd(r,small)
            if h==1:break
            r//=h
        if r>1:
            assert all(r%t for t in range(2,isqrt(r)+1))
            q=next(q for q in range(2,100) if gcd(q,r-1)==1 and elementary(d,int(r),q)[j])
            print("odd witness",d,r,q)
        count+=1
    assert count==2048
    print("PASS additional odd centers",count)

def replay():
    used=Counter()
    for name,lo,hi in [('gap5.log',2049,4096),('gap5b.log',4097,6144)]:
        lines=read(name).splitlines()
        extras=[tuple(map(int,t.split()[1:])) for t in lines if t.startswith('extra ')]
        tot=cen=0
        for d in range(lo,hi+1):
            for j in range(2,d//2+1):
                if 2*(2*j+(d%2))<=d or d==2*j+(d%2):
                    # When d is odd and d=2j+1, (16) allows D=N/2 as well.
                    tot+=1
                    cen+=2*j==d
        diff=(hi-lo+1)//2
        assert lines[-1]==f'PASS gap {lo} {hi} pairs {tot-diff} centers {cen} extra {len(extras)}'
        print('PASS',name,'pairs plus odd centers',tot,'even centers',cen)
        for d,j,p,last,forced in extras:
            assert lo<=d<=hi and 2*(2*j+d%2)<=d
            assert p>16384 and all(p%t for t in range(2,isqrt(p)+1))
            E=elementary(d,p,1)
            assert not E[j] and not E[d-j]
            for q in range(2,last+1):
                if gcd(q,p-1)==1:
                    F=elementary(d,p,q)
                    if F[j] or F[d-j]:
                        used[q]+=1
                        break
            else:raise AssertionError((d,j,p))
    print('PASS independent field witnesses',sum(used.values()),dict(sorted(used.items())))

def colors(p,N):
    return {(x+y)%N for x,y in p.items()}

def restore(p,X,B,N):
    # Labels = row values, positions = column values, one extra column.
    old=colors(p,N)
    assert len(old)==len(p)==len(set(p.values()))
    nflip=0
    for x in sorted(X-p.keys()):
        s,t=sorted(B-set(p.values()))[:2]
        c=(x+s+t)%N
        incoming={(c-a-b)%N:a for a,b in p.items()}
        y=s
        while y in incoming:
            a=incoming[y]
            y,p[a]=p[a],y
            nflip+=1
        p[x]=t
        new=colors(p,N)
        assert len(new)==len(p)==len(set(p.values())) and old<new
        old=new
    assert p.keys()==X and set(p.values())<=B
    return nflip

def walks():
    tests=flips=dups=broken=0
    for N in range(3,7):
        G=set(range(N))
        for m in range(1,N):
            X=set(range(m))
            B=set(range(m+1))
            for col in permutations(sorted(B),m):
                p=dict(enumerate(col))
                old=colors(p,N)
                if len(old)!=m:continue
                F=G-old
                # Rows are all residues, the arbitrary dummy completion is explicit.
                allp=p | dict(zip(sorted(G-X),sorted(G-set(col))))
                inv={b:a for a,b in allp.items()}
                for k in (2,3):
                    total_conf=0
                    for word in product(F,repeat=k):
                        dist=[Counter() for _ in range(k+1)]
                        for start in G:
                            seq=[start]
                            for f in word:
                                seq.append(inv[(f-seq[-1])%N])
                            for i,x in enumerate(seq):dist[i][x]+=1
                            vertices=set()
                            keep=set()
                            for i,x in enumerate(seq):
                                if x in X and x not in vertices:
                                    vertices.add(x); keep.add(i)
                            r=Counter(seq); u=Counter(word)
                            vc=sum(a*(a-1)//2 for a in r.values())
                            fc=sum(a*(a-1)//2 for a in u.values())
                            total_conf+=4*vc+2*fc
                            dups+=int(bool(vc+fc))
                            retain={a:b for a,b in p.items() if a not in vertices}
                            used=set()
                            for i,f in enumerate(word):
                                if i in keep and i+1 in keep and f not in used:
                                    retain[seq[i]]=p[seq[i+1]]
                                    used.add(f)
                            broken+=int(len(used)<k)
                            t=len(retain)
                            assert colors(retain,N)==(old-{(x+p[x])%N for x in vertices})|used
                            flips+=restore(retain,X,B,N)
                            new=G-colors(retain,N)
                            assert len(new)==len(F)
                            # An inequality for every function G -> [-1,1] holds
                            # iff the sum of absolute coefficients fits the constant.
                            diff=Counter(new);diff.subtract(F)
                            y=Counter((x+p[x])%N for x in seq if x in X)
                            y.subtract(word)
                            z=y.copy();z.subtract(diff)
                            assert sum(map(abs,z.values()))<=1+3*sum(x not in X for x in seq)+4*vc+2*fc
                            e=[i for i in range(k) if seq[i] in X and seq[i+1] in X]
                            z=Counter((x+p[x])%N for x in seq if x in X)
                            z.subtract(word[i] for i in e);z.subtract(diff)
                            assert sum(map(abs,z.values()))<=sum(x in X for x in seq)-len(e)+4*vc+2*fc
                            assert t>=m-k-1
                            tests+=1
                        assert all(q==Counter(G) for q in dist)
                    assert total_conf*len(F)<=N*len(F)**k*k*(3*k+1)
    print('PASS full walk tests',tests,'with repetitions',dups,'shortened',broken,'reflected cells',flips)

def cycle(N,rows,cols,u,available,blocked,rng):
    # Optional skip at every stage. Use distinct greedy colors globally.
    indices=set(range(len(rows)))-blocked
    left=set(available)
    def grow(reverse):
        paths={u:[u]}
        def extend(c):
            a,b=(cols,rows) if reverse else (rows,cols)
            hit={b[j]:j for j in indices-paths.keys()}
            return {hit[(c-a[i])%N]:w+[hit[(c-a[i])%N]] for i,w in paths.items() if (c-a[i])%N in hit}
        while len(paths)*2<len(rows)+2:
            c=max(left,key=lambda c:len(extend(c)))
            add=extend(c)
            assert add
            left.remove(c)
            paths.update(add)
        return paths
    f=grow(False);g=grow(True)
    middle=rng.choice(sorted((f.keys()&g.keys())-{u}))
    walk=f[middle]+g[middle][-2::-1]
    assert walk[0]==walk[-1]==u
    simple=[]
    for v in walk[:-1]:
        if v in simple: simple=simple[:simple.index(v)+1]
        else:simple.append(v)
    assert len(simple)>=2
    return simple

def repairs():
    # Deliberately make every initial color have an owner. Install the
    # disjoint cycles and check all unchanged and changed pairs together.
    rng=Random(201005)
    tests=owned=0
    for N in (151,211,257):
        for d in (2,3):
            m=N//3
            X=rng.sample(range(N),m)
            B=X.copy()
            M={(a+b)%N:i for i,(a,b) in enumerate(zip(X,B))}
            F=set(range(N))-M.keys()
            for _ in range(16):
                for t in range(50000):
                    x,y=rng.choices(sorted(set(range(N))-set(X)),k=2)
                    links=rng.sample(X,d-1)
                    new=[(a+b)%N for a,b in zip([x]+links,links+[y])]
                    if len(set(new))==d and all(c in M and X[M[c]] not in links for c in new):break
                else:raise AssertionError
                owners={M[c] for c in new}
                block=owners|{X.index(i) for i in links}
                slots=dict(zip(X,B))
                for a,b in zip([x]+links,links+[y]):slots[a]=b
                pool=F.copy()
                for u in sorted(owners):
                    route=cycle(N,X,B,u,pool,block-{u},rng)
                    block.update(route)
                    for a,b in zip(route,route[1:]+route[:1]):
                        pool.remove((X[a]+B[b])%N)
                        slots[X[a]]=B[b]
                    owned+=1
                assert set(slots)==set(X)|{x} and set(slots.values())==set(B)|{y}
                assert len(colors(slots,N))==m+1
                tests+=1
    print('PASS planted repairs',tests,'owners released by disjoint cycles',owned)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    odd_centers()
    replay()
    walks()
    repairs()
