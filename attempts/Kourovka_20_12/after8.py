"""A small checked derivation after solving a few extra relations.
Discovery is optional. Only check_after is needed for the archive."""
if not __debug__: raise RuntimeError('assertions required')
from parallel7 import F, clean, inv, relator, transform
from check_forks import amenable_word, conjugates
from itertools import product, combinations

def check_after(p,data,conflict):
    tag,rules,rest,edges,final=conflict
    assert tag=='after'
    keys=[t for t,_ in rules]+rest
    assert len(set(keys))==len(keys) and keys
    assert all(type(k) is int and k!=1 and k in p.words for k in keys)
    eqs={k:p.words[k] for k in keys}
    factors=[w for H in data for w in H]
    for k,h in rules:
        w=eqs.pop(k)
        assert type(h) is int and 1<=h<=5
        a=bytes([F+h])
        assert (w+inv(w)).count(a)==1
        if a not in w: w=inv(w)
        x,y=w.split(a)
        u=inv(y+x)
        def replace(s):
            return clean(b''.join(u if c==F+h else inv(u) if c==F-h else bytes([c]) for c in s))
        factors=list(map(replace,factors))
        eqs={k:relator(replace(v)) for k,v in eqs.items()}
    true=set(eqs.values())
    for r,s in edges:
        u,v=r.encode('ascii'),s.encode('ascii')
        assert all(1<=abs(c-F)<=5 for c in u+v)
        assert relator(u) in true and relator(v) in true
        true.add(relator(u+inv(v)))
    gens={abs(c-F) for w in factors for c in w}
    goal=final.encode('ascii')
    assert len(gens)==2 and goal and goal in true and relator(goal)==goal
    assert amenable_word(goal,gens)
    p.emit(*[-k for k in keys])

def combine(eqs,factors,rules):
    letters={abs(c-F) for w in factors for c in w}
    assert len(letters)==2
    source={w:k for k,w in reversed(list(eqs.items())) if w and all(abs(c-F) in letters for c in w)}
    seen=set(source)
    parents={}
    def certificate(w):
        used=[];joins=[];done=set()
        def follow(t):
            if t in done: return
            done.add(t)
            if t in source:
                used.append(source[t])
                return
            l,r=parents[t]
            follow(relator(l));follow(relator(r))
            joins.append([l.decode(),r.decode()])
        follow(w)
        return ['after',rules,used,joins,w.decode()]
    def order(t):return (len(t),t)
    for t in sorted(seen,key=order):
        if len(t)<=18 and amenable_word(t,letters):return certificate(t)
    tested=set()
    for depth in range(4):
        before=len(seen)
        for r,s in combinations(sorted(seen,key=order)[:55],2):
            if (r,s) in tested or len(s)>19: continue
            tested.add((r,s))
            for a,b in product(conjugates(r),conjugates(s)):
                t=relator(a+inv(b))
                if not t or len(t)>14 or t in seen:continue
                seen.add(t)
                parents[t]=a,b
                if amenable_word(t,letters):return certificate(t)
        if len(seen)==before:break

def discover(p,data,keys):
    # Try short triangular systems first. All emitted relations are checked
    # separately against the branch formula, including the eliminated letters.
    start={k:p.words[k] for k in keys if k!=1}
    attempts=0
    def search(eqs,inputs,rules):
        nonlocal attempts
        letters={abs(c-F) for w in inputs for c in w}
        if len(letters)==2:
            attempts+=1
            return combine(eqs,inputs,rules)
        if len(rules)>=3 or attempts>=5:return
        seen=set()
        for k,w in sorted(eqs.items(),key=lambda t:(len(t[1]),t[0])):
            if len(w)>13:break
            for h in sorted({abs(c-F) for c in w},reverse=True):
                if h not in letters:continue
                a=bytes([F+h])
                if (w+inv(w)).count(a)!=1:continue
                l,r=(w if a in w else inv(w)).split(a)
                rule=a,inv(r+l)
                if rule in seen:continue
                seen.add(rule)
                nxt={j:t for j,u in eqs.items() if j!=k and (t:=relator(transform(rule,u)))}
                if not nxt:continue
                out=search(nxt,[transform(rule,s) for s in inputs],rules+[[k,h]])
                if out:return out
                if attempts>=5:return
    return search(start,[u for H in data for u in H],[])

