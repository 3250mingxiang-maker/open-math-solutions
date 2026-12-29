"""Small exact orbit experiments for Kourovka 19.108. Only the standard library."""
from itertools import product
from collections import Counter, deque
from math import prod, gcd, lcm
from random import Random
import json

def add(u,v,m):
    return tuple((a+b)%n for a,b,n in zip(u,v,m))

def act(g,v,m):
    return tuple((b+sum(a*x for a,x in zip(row,v)))%n for b,row,n in zip(g[0],g[1],m))

def orb(gens, v, m, stop=None):
    seen={v}
    todo=deque([v])
    while todo:
        w=todo.popleft()
        for g in gens:
            y=act(g,w,m)
            if stop is not None and y==stop: return None
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen

def linearize(g, e):
    # The first coordinate has order e, a multiple of the exponent.
    t,M=g
    return ((0,)*(len(t)+1),((1,)+(0,)*len(t),)+tuple((a,)+row for a,row in zip(t,M)))

def scalar(k,n):
    return ((0,)*n,tuple(tuple(k*int(i==j) for j in range(n)) for i in range(n)))

def order(x,m):
    return lcm(*(n//gcd(n,u) for u,n in zip(x,m)))

def fourier_nonzero(O,x,m,p):
    e=max(m)
    c=Counter(sum(a*b*(e//n) for a,b,n in zip(x,y,m))%e for y in O)
    return any(c[i]!=c[(i+e//p)%e] for i in c)

def periods(O,m,d):
    return all(tuple((x+d*(i==j))%n for j,(x,n) in enumerate(zip(v,m))) in O
               for i,mod in enumerate(m) if d%mod for v in O)

def audit(O,m,p):
    assert prod(m)%len(O)==0
    d=prod(m)//len(O)
    supp=Counter(order(x,m) for x in product(*map(range,m)) if fourier_nonzero(O,x,m,p))
    assert periods(O,m,d)==all(d%r==0 for r in supp)
    return dict(moduli=m,orbit=len(O),ratio=d,support_by_order=dict(sorted(supp.items())))

def small():
    # D16. The sign action is not the full group of principal units at 2.
    a=audit({(1,),(7,)},(8,),2)
    assert a['ratio']==4 and a['support_by_order'][8]==4
    # On Z/9 x Z/3 the two indicated affine maps commute and have order 3.
    gs=[((1,0),((1,-3),(1,1))),((0,1),((-2,0),(0,1)))]
    mm=(9,3)
    for v in product(*map(range,mm)):
        g,h=gs
        assert act(g,act(h,v,mm),mm)==act(h,act(g,v,mm),mm)
        for u in gs:
            assert act(u,act(u,act(u,v,mm),mm),mm)==v
    m=(9,)+mm
    O=orb([linearize(g,9) for g in gs]+[scalar(4,3)],(1,0,0),m)
    b=audit(O,m,3)
    assert b['ratio']==9 and 9 in b['support_by_order']
    ex=next(x for x in product(*map(range,m)) if order(x,m)==9
        and fourier_nonzero(O,x,m,3) and not fourier_nonzero(O,tuple(3*a for a in x),m,3))
    b['missing_cube']=ex
    # A nonabelian regular affine group. The radical ring is strictly upper
    # triangular 3x3 matrices over Z/9 in coordinates 12,23,13.
    gs=[((1,0,0),((1,0,0),(0,1,0),(0,1,1))),((0,1,0),((1,0,0),(0,1,0),(0,0,1)))]
    m=(9,9,9,9)
    O=orb([linearize(g,9) for g in gs]+[scalar(4,4)],(1,0,0,0),m)
    assert len(O)==3*9**3 and periods(O,m,3)
    c=dict(moduli=m,orbit=len(O),ratio=prod(m)//len(O),periods=True)
    return a,b,c

def pair_obstruction():
    # In Hol(C27 x C9) take two affine maps sending zero to a lift of
    # (1,0) and (3,0), respectively, modulo Z=<(9,0)>.
    # The p-Sylow of Aut consists of the indicated linear parts.
    m=(27,9)
    masks=Counter()
    for a,b,c,d in product(range(9),range(9),range(9),range(3)):
        M=((1+3*a,3*b),(c,1+3*d))
        for i in range(3):
            for u in (1,3):
                g=((u+9*i,0),M)
                y=(0,0)
                for _ in range(9):
                    y=act(g,y,m)
                    if y in ((9,0),(18,0)): break
                else:
                    masks[(u,c%3)]+=1
    # Any transitive lift requires h with translation 3 mod 9, hence c_h nonzero
    # mod 3. By composing it with some power on the LEFT of a translation by
    # 1, we get an element with c=0 mod 3 and translation a unit mod 3.
    # Its translation may have nonzero second component. Test every such map.
    assert masks[(3,0)]==0
    checks=0
    for a,b,c,d in product(range(9),range(9),range(0,9,3),range(3)):
        M=((1+3*a,3*b),(c,1+3*d))
        # ninth iterate at zero is linear in translation, so two columns suffice.
        for t,expect in [((1,0),(9,0)),((0,1),(0,0))]:
            y=(0,0)
            for _ in range(9): y=act((t,M),y,m)
            assert y==expect
            checks+=1
    return dict(single_map_candidates=9*9*9*3*3*2,
        survivors={str(k):v for k,v in sorted(masks.items())},ninth_power_columns=checks)

def random_search():
    rng=Random(19108)
    out=[]
    for m in ((27,9,9),(27,9,9,9),(27,27,9),(27,9,3,3),(27,27,27),(27,9,9,3)):
        n=len(m)
        z=(9,)+(0,)*(n-1)
        zero=(0,)*n
        counts=Counter()
        for _ in range(750):
            gs=[]
            for u in (1,3):
                M=tuple(tuple((int(i==j)+rng.randrange(q)*max(1,q//r,3 if q==r and j>=i else 1))%q
                          for j,r in enumerate(m)) for i,q in enumerate(m))
                gs.append(((u+9*rng.randrange(3),)+(0,)*(n-1),M))
            # If z is reached there cannot be an orbit which is a section.
            # Discard also when a collision occurs in another fiber.
            todo=deque([zero])
            seen={zero}
            while todo:
                v=todo.popleft()
                for g in gs:
                    w=act(g,v,m)
                    if w in seen: continue
                    if add(w,z,m) in seen or add(w,tuple(-a for a in z),m) in seen: break
                    seen.add(w)
                    todo.append(w)
                else: continue
                counts['collision']+=1
                break
            else:
                counts[str(len(seen))]+=1
                if len(seen)*3==prod(m):
                    print("CANDIDATE",m,gs,flush=True)
        out.append(dict(moduli=m,counts=dict(counts)))
    return out

if __name__=='__main__':
    print(json.dumps(dict(controls=small(),rank_two=pair_obstruction(),sample=random_search()),indent=2))
