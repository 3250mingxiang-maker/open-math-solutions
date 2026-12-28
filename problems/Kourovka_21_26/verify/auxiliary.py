"""Exact tests of the auxiliary action, diagonal blocks and weight separation."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json

from a5_fiber import A, G, U, P, W, conj, mul, even, cycle, identity, inverse


def table(hist):
    return [[*t,n] for t,n in sorted(hist.items())]


def normalizers():
    # Enumerate all subgroups by adjoining arbitrary generators.
    todo=[(frozenset([identity]),())]
    seen={todo[0][0]}
    for h,gens in todo:
        for a in sorted(A-h):
            k=gens+(a,)
            orbit=[identity]
            cur={identity}
            for x in orbit:
                for t in k:
                    y=mul(x,t)
                    if y not in cur:
                        cur.add(y)
                        orbit.append(y)
            q=frozenset(cur)
            if q not in seen:
                todo.append((q,k))
                seen.add(q)
    assert len(seen)==59 and A in seen
    hist=Counter()
    for c in seen-{A}:
        n=sum(conj(g,c)==c for g in A)
        index=n//len(c)
        orbit_bound=(60//len(c))//(index & -index)
        assert orbit_bound>=(60//n if len(c)>1 else 15)>=5
        hist[len(c),n,orbit_bound]+=1
    return table(hist)


def transfer():
    # Elements of G are (g,b); in its odd cover add a third coordinate c.
    # Each additive factor of order three is inverted by odd g.
    s=cycle(1,2)
    sig={g:1 if even(g) else -1 for g in G}
    def cosets(h):
        return {g:min(mul(g,x) for x in h) for g in G}
    nu,xp=cosets(U),cosets(P)
    positions=sorted({nu[a] for a in A})
    alphabet=sorted(set(xp.values()))
    points=list(product(alphabet,range(3)))
    assert (len(positions),len(points))==(15,45)
    normal=[g for g in G if conj(g,U)==U]
    assert len(normal)==24
    ww=list(product(normal,range(3),range(3)))
    assert len(ww)==216
    def conjugate(g,a):
        return mul(mul(g,a),inverse(g))
    ca={(g,a):nu[conjugate(g,a)] for g in normal for a in positions}
    cb={(g,b):xp[mul(g,b)] for g in normal for b in alphabet}
    def act(g,j,z):
        a,(b,r)=z
        return (ca[g,a],(cb[g,b],(j+sig[g]*r)%3))
    zs=list(product(positions,points))
    assert len(zs)==675
    def kpoint(g,xi):
        b,r=xi
        return cb[g,b]==b and (sig[g]*r-r)%3==0
    d_orb={z:frozenset(act(g,0,z) for g in U) for z in zs}
    sizes=Counter()
    checks={}
    for z in zs:
        d=d_orb[z]
        orbit={act(g,j,z) for g,i,j in ww}
        # Check correction within D and the orbit-stabilizer comparison.
        assert all(len(d_orb[r])==len(d) and d_orb[r]<=orbit for r in orbit)
        downstairs={d_orb[r] for r in orbit}
        assert len(orbit)==len(d)*len(downstairs)
        l={g for g in P if act(g,0,z)==z}
        bary={sig[g] for g in P if act(g,0,z) in d}
        assert bary=={sig[g] for g in l}
        a,xi=z
        assert l=={g for g in P&conj(a,P) if kpoint(g,xi)}
        assert len(l)==len(U&l)*len(bary)
        checks[z]=len(l&U),len(bary)
        sizes[len(orbit),len(d),len(l&U),len(bary),54//len(downstairs)]+=1
    fibers=Counter()
    for g,i in product(G,range(3)):
        y=identity if sig[g]==1 else s
        a=mul(g,y)
        assert a in A and mul(a,y)==g
        shadow={1,-1} if i==0 else {1}
        # Right Sylow conjugates in G are computed before intersection.
        aligned={conjugate(y,t) for t in P if (i*(1-sig[t]))%3==0}
        actual={conjugate(g,t) for t in P if (i*(1-sig[t]))%3==0}
        assert aligned=={t for t in P if sig[t] in shadow}
        assert P&actual==P&conj(a,P)&{t for t in P if sig[t] in shadow}
        for xi in points:
            k,b=checks[nu[a],xi]
            actives={t for t in P&actual if kpoint(t,xi)}
            assert len(actives)==k*min(len(shadow),b)
            assert len(actives&U)==k
            fibers[len(shadow),k,b,len(actives)]+=1
    assert sum(fibers.values())==16200
    return table(sizes),table(fibers)


def ratios():
    """Compute the full twisted right difference table in §97.2."""
    labels=(identity,cycle(3,4,5),cycle(2,3,4))
    tau=cycle(1,2)
    rows=[]
    pools=[]
    for i,x in enumerate(labels):
        assert x in A
        values=set()
        for j,y in enumerate(labels):
            if i==j:
                continue
            for b,h in enumerate((identity,tau)):
                z=mul(h,mul(mul(inverse(x),y),h))
                assert z in A and z!=identity
                values.add(z)
                rows.append([i,j,b,*(a+1 for a in z)])
        pools.append(values)
    assert len(set.union(*pools))==sum(map(len,pools))==10
    return rows


def diagonal():
    tau=cycle(1,2)
    def flip(g):
        return mul(tau,mul(g,tau))
    assert W&conj(tau,W)=={identity}
    two=[]
    for e in (0,1):
        swaps={x:(flip(inverse(x)) if e else inverse(x)) for x in A}
        assert all(swaps[swaps[x]]==x for x in A)
        fixed=sum(x==z for x,z in swaps.items())
        assert fixed==(10 if e else 16)
        two.append([e,fixed,(60-fixed)//2])
    more=[]
    for k in (3,4):
        # Sylow on the first two, or on two pairs. Store permutations
        # as inverse images to act on words by pullback.
        perms=[u for u in permutations(range(k))
               if all(u[j]//2==u[j^1]//2 for j in range(k//2*2))]
        assert len(perms)==(2 if k==3 else 8)
        def shift(v,t):
            return tuple(v[i] for i in t)
        def rep(v):
            z=inverse(v[-1])
            return tuple(mul(x,z) for x in v[:-1])
        words=[v for v in product(sorted(W),repeat=k)
               if len({shift(v,p) for p in perms})==len(perms)]
        assert len(words)==(100 if k==3 else 360)
        for bits in product((0,1),repeat=k):
            moves=[]
            for p in perms:
                change={bits[p[i]]^bits[i] for i in range(k)}
                if len(change)==1:
                    moves.append((p,change.pop()))
            paths=set()
            reps=set()
            for v in words:
                u=tuple(flip(z) if e else z for z,e in zip(v,bits))
                reps.add(rep(u))
                orb={rep(tuple(flip(z) if c else z for z in shift(u,p)))
                     for p,c in moves}
                assert len(orb)==len(moves)
                paths.add(min(orb))
            assert len(paths)*len(moves)==len(reps) and len(paths)>=3
            more.append([k,*bits,len(moves),len(words),len(reps),len(paths)])
    return two,more


def weight():
    # Work on the nine weight spaces indexed by two nontrivial characters.
    # Each has multiplicity two over the field of three elements.
    units=[u for u in product(range(3),repeat=2) if u!=(0,0)]
    def mat(a,v):
        x,y,z,t=a
        i,j=v
        return ((x*i+y*j)%3,(z*i+t*j)%3)
    def multiply(a,b):
        i,k=mat(a,(b[0],b[2]))
        j,l=mat(a,(b[1],b[3]))
        return (i,j,k,l)
    mats=[(1,0,0,1)]
    # Multiplication by 1+i and field conjugation on F_9, i^2=-1.
    for m in mats:
        for a in [(1,2,1,1),(1,0,0,2)]:
            u=multiply(a,m)
            if u not in mats:
                mats.append(u)
    assert len(mats)==16 and all(set(mat(m,u) for u in units)==set(units) for m in mats)
    phases=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    ix=list(product(range(3),repeat=2))
    hist=Counter()
    for hole,a,b in product(ix,units,units):
        words={t:(0,0) if t==hole else a if t[0]==t[1] else b for t in ix}
        tab={(q,t):mat(q,w) for q in mats for t,w in words.items()}
        kernel=whole=after=0
        for g,h,s,q in product(phases,phases,range(2),mats):
            if s and hole[0]!=hole[1]:
                continue
            if all(tuple((g[i]*h[j]*v)%3 for v in tab[q,(j,i) if s else (i,j)])==
                   words[i,j] for i,j in ix):
                whole+=1
                kernel+=int(s==0 and q==mats[0])
                after+=int(g==h==phases[0])
        rank=1+int((a[0]*b[1]-a[1]*b[0])%3!=0)
        assert kernel==1 and after<=whole
        assert after==(1+(hole[0]==hole[1]))*(1+(rank==1))
        hist[int(hole[0]==hole[1]),rank,whole,kernel,after]+=1
    assert sum(hist.values())==576
    return table(hist)


def main():
    groups=normalizers()
    orbit,fiber=transfer()
    pair,trees=diagonal()
    weights=weight()
    out=dict(groups=groups,orbits=orbit,fibers=fiber,pair=pair,trees=trees,weights=weights,ratios=ratios())
    print("A5 subgroup, orbit and transfer rows",len(groups),len(orbit),len(fiber))
    print("Diagonal tests",pair,len(trees),"twisted ratios",len(out["ratios"]))
    print("Weight tests",weights)
    Path("auxiliary.json").write_text(json.dumps(out,separators=(",",":")).replace(
        "],[","],\n[")+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
