"""Independent Round 8 coverage in signed words, without the formula builder."""
if not __debug__: raise RuntimeError("assertions required")
from cover7 import B, E, P, local, encode, bad, red, eq, inv, pivot
from rank6 import catalog, block
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache


@lru_cache(None)
def main_cover(i):
    left,right=catalog()[i]
    assert i in (2,3) and left==((0,1),(0,1)) and right==((0,2),(1,i))
    # Translate B on the left by x^-1 and interchange the elements of E.
    pi=[1,0,i,5-i]
    images=[red((-1,)+B[k]) for k in pi]
    def sigma(w):
        return red(tuple(x for t in w for x in (images[t] if t>0 else inv(images[-t]))))
    assert images[0]==() and all(sigma(sigma(b))==b for b in B)
    assert {red(u+(1,)) for u in E}==set(map(sigma,E))
    F=[((),inv(B[k])+B[h]) for h,k in right]
    assert list(map(sigma,F[0]))==list(F[1])
    R=[{red(b+t) for b,t in product(B,f)} for f in F]
    assert len(P)==len(R[0])==len(R[1])==7
    local_words,S=local(2)
    lifts=[]
    for j,f in enumerate(F):
        q=defaultdict(list)
        for h,b,t in product(range(2),range(4),range(2)):
            q[red(E[h]+B[b]+f[t])].append((h,b,t))
        assert dict(Counter(map(len,q.values())))=={1:9,2:2,3:1}
        assert Counter({k:len(v) for k,v in q.items()})==block(left[0],right[j])
        if j==0: assert {k:v[0][0] for k,v in q.items() if len(v)==1}==S
        lifts.append(q)
    assert {sigma(k):[(1-h,pi[b],t) for h,b,t in v] for k,v in lifts[0].items()}=={
        k:sorted(v,key=lambda u:(1-u[0],pi[u[1]],u[2])) for k,v in lifts[1].items()}
    H=[{eq(a+inv(b)) for a,b in combinations(q,2)} for q in lifts]
    assert {eq(sigma(w)) for w in H[0]}==H[1]
    square=eq((1,1,-2,-2))
    assert H[0]==local_words|bad|{square}
    assert {eq(sigma(w)) for w in bad}==bad
    # Compare all the collisions left after the inner branch with the events
    # used in the threshold calculation. Each local square has only one lift pair.
    events=[]
    for j,q in enumerate(lifts):
        special=eq(sigma(square)) if j else square
        assert not pivot(special)
        allowed=[(a,b) for a,b in combinations(q,2) if eq(a+inv(b))==special]
        (s,t),=allowed
        assert len(q[s])==len(q[t])==1 and q[s][0][0]!=q[t][0][0]
        events.append(frozenset(((j,s),(j,t))))
    for a,u in lifts[0].items():
        for b,v in lifts[1].items():
            if len(u)==len(v)==1 and u[0][0]!=v[0][0]:
                events.append(frozenset(((0,a),(1,b))))
    assert len(events)==len(set(events))==43
    X={red(a+inv(b)) for a,b in product(P,repeat=2)}
    X={w for w in X if w not in P and inv(w) not in P and red(w+(1,))!=red((1,)+w)}
    assert len(X)==24 and set(map(inv,X))==set(map(sigma,X))==X
    Y={red(inv(t)+s) for s,t in product(*R)}
    Y={z for z in Y if inv(z) not in R[1] and red((1,)+z) not in R[0]
        and len(set(F[0])|{red(t+z) for t in F[1]})==4}
    assert len(Y)==25+i and {inv(sigma(w)) for w in Y}==Y
    Xr={min(w,inv(w),sigma(w),inv(sigma(w))) for w in X}
    Yr={min(w,inv(sigma(w))) for w in Y}
    assert (len(Xr),len(Yr))==((6,15) if i==2 else (7,17))
    out=[(mode,encode(w)) for mode,V in [('inner',local_words),('row',Xr),('col',Yr)] for w in sorted(V)]
    return out+[('many',b'')],set(events),[{encode(t) for t in group} for group in H]


@lru_cache(None)
def diagonal_cover():
    (L,M),(I,J)=catalog()[13]
    assert (L,M,I,J)==((0,1),(0,2),(1,3),(2,3))
    S=block(L,J)
    T=block(M,I)
    assert S[(1,)]==1 and all(Counter(q.values())=={1:8,2:4} for q in (S,T))
    here={eq(a+(-1,)) for a in S if a!=(1,)}
    across={eq((4,)+b+(5,-1)) for b in T}
    assert (len(here),len(across),len(here&bad))==(10,12,4)
    assert here.isdisjoint(across) and all(map(pivot,here|across))
    reps=sorted(here|across)
    return [encode(w) for w in reps],[j for j,w in enumerate(reps) if w not in bad]

@lru_cache(None)
def five_cover():
    left,right=catalog()[5]
    assert left==((0,1),(0,1)) and right==((2,3),(2,3))
    lifts=block(left[0],right[0])
    assert Counter(lifts.values())=={1:8,2:4}
    identities={eq(s+inv(t)) for s,t in combinations(lifts,2)}
    assert bad<identities and len(identities)==26 and all(map(pivot,identities))
    # Compute the maps by changing the bases of the actual three factors.
    perms=((1,0,2,3),(0,1,3,2),(2,3,0,1))
    def action(p):
        change=p[0]==2
        V=[inv(B[b]) if change else B[b] for b in p]
        images=[red(b+inv(V[0]) if change else inv(V[0])+b) for b in V]
        def act(w):
            return red(tuple(x for t in w for x in (images[t] if t>0 else inv(images[-t]))))
        return act
    actions=list(map(action,perms))
    f=(-3,2)
    T={red(s+f) for s in P}
    assert set(lifts)==P|T and len(P&T)==2
    assert {actions[0](s) for s in lifts}==set(lifts)
    assert {actions[1](s) for s in lifts}=={red(s+inv(f)) for s in lifts}
    assert {actions[2](s) for s in lifts}=={red(inv(s)+(2,)) for s in lifts}
    assert all({eq(h(s)) for s in bad}==bad for h in actions)
    def orbits(words,ops):
        # Coarsen the discrete partition to a fixed point.
        part={s:s for s in words}
        while True:
            new={s:min([part[s]]+[part[op(s)] for op in ops]) for s in words}
            if new==part: break
            part=new
        return [{encode(s) for s in words if part[s]==r} for r in sorted(set(part.values()))]
    local=orbits(identities-bad,[lambda w,h=h:eq(h(w)) for h in actions])
    binary={red(s+inv(t)) for s,t in product(P,repeat=2)}
    row={w for w in binary if w not in P and inv(w) not in P and red(w+(1,))!=red((1,)+w)}
    cross={red(s+inv(t)) for s,t in product(lifts,repeat=2)}-binary
    cross={w for w in cross if red(w+(1,))!=red((1,)+w)}
    ops=actions[:2]+[inv]
    assert (len(row),len(cross))==(24,50)
    out=local,orbits(row,ops),orbits(cross,ops)
    assert list(map(len,out))==[4,4,9]
    return out

if __name__=='__main__':
    for i in (2,3):
        print('PASS',i,Counter(m for m,w in main_cover(i)[0]))
    print('PASS diagonal',diagonal_cover()[1])
    print('PASS marking 5 orbit counts',list(map(len,five_cover())))
