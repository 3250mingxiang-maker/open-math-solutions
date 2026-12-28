"""Independent local lift counts and a shift cover for two inner orbits.
The cover is necessary only. No assumption about absent further cross contacts.
"""
if not __debug__: raise RuntimeError('assertions required')
from signed8 import five_cover
from cover7 import B, E, red, eq, inv, encode
from check_forks import amenable_word
from collections import Counter,defaultdict
from itertools import product,combinations

def data(j):
    assert j in (1,3)
    # x = d^-1 y d^-1 or (y d^-1)^2 respectively.
    x=(-3,2,-3) if j==1 else (2,-3,2,-3)
    return ((),inv(x)), ((),x,(2,),(3,)), ((),(-3,2))

def check():
    orbs=five_cover()[0]
    out=[]
    for j in (1,3):
        L,M,R=data(j)
        def morph(t):
            return red(tuple(a for b in t for a in (M[b] if b>0 else inv(M[-b]))))
        field=defaultdict(list)
        for a,b,c in product(range(2),range(4),range(2)):
            s=red(E[a]+B[b]+R[c])
            field[s].append((a,b,c))
            assert morph(s)==red(L[a]+M[b]+R[c])
        assert len(field)==12
        actual=Counter(morph(s) for s,v in field.items() for _ in v)
        assert Counter(actual.values())=={1:6,2:5}
        assert {k for k,v in actual.items() if v==2}=={(),R[1],(2,),red(L[1]+(2,)),(3,)}
        forced=[]; spare=[]; count=Counter()
        for s,t in combinations(field,2):
            h=encode(eq(s+inv(t)))
            u=eq(morph(s)+inv(morph(t)))
            if not u:
                assert h==min(orbs[j])
                forced.append({s,t})
            elif h in orbs[0]|orbs[2]:
                count['earlier']+=1
                continue
            elif amenable_word(encode(u),{2,3}):
                count['amenable']+=1
                continue
            else:
                spare.append({s,t})
            assert len(field[s])==len(field[t])==1
            assert all(field[s][0][i]!=field[t][0][i] for i in range(3))
        assert forced==[{(3,),(-1,-3,2) if j==1 else (-1,2,-3,2)}]
        assert spare==([{(1,),(-1,2,-3,2)}] if j==1 else [])
        assert sum(count.values())+len(forced)+len(spare)==66
        out.append((j,count['earlier'],count['amenable'],len(forced),len(spare)))
    return out

def segment():
    # In m5-3 right translate by d^-1. The signed basis here is still y,d.
    E,B,F=data(3)
    D=(-3,)
    v=(2,-3)
    u=red(v+v)
    assert E==((),inv(u))
    B1={red(b+D) for b in B}
    F1={red((3,)+c+D) for c in F}
    assert B1=={(),v,D,red(u+D)} and F1=={(),v}
    X={(),v,inv(v)}
    M={(),D,red(D+v)}
    assert len(M)==3
    C=Counter(red(e+b+c) for e,b,c in product(E,B1,F1))
    assert len(C)==11 and Counter(C.values())=={1:6,2:5}
    assert set(C)<={red(x+y+m) for x,y,m in product(X,X,M)}
    assert {s for s in C if C[s]==1}=={red(t+m) for t,m in product([u,inv(u)],M)}
    return (len(C),sum(n==1 for n in C.values()),len(M))

def shifts(j):
    # Row and column shift inversions are independent via global translations.
    E,B,F=data(j)
    P={red(a+b) for a,b in product(E,B)}
    Q={red(b+c) for b,c in product(B,F)}
    S={red(a+b+c) for a,b,c in product(E,B,F)}
    assert len(S)==11 and len(P)==len(Q)==7
    def wins(w):
        return (w<inv(w) and w not in P and inv(w) not in P and
                red(w+E[1])!=red(E[1]+w))
    def zins(z):
        return (z<inv(z) and red(B[2]+z) not in Q and red(B[2]+inv(z)) not in Q and
                red(z+F[1])!=red(F[1]+z))
    def rows(T):
        return {w for s,t in product(T,repeat=2) if wins(w:=red(s+inv(t)))}
    def cols(T):
        return {z for s,t in product(T,repeat=2) if zins(z:=red(inv(s)+t))}
    W,Z=rows(S),cols(S)
    # An axial contact on one side and a contact across the other partition.
    R={(w,z) for w in W for z in cols(S|{red(w+s) for s in S})}
    C={(w,z) for z in Z for w in rows(S|{red(s+z) for s in S})}
    assert R&C==set(product(W,Z))
    return W,Z,R|C

if __name__=='__main__':
    print(check())
    for j in (1,3):
        print(j, list(map(len,shifts(j))))
