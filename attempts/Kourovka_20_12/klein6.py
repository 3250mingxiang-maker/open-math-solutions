"""A sufficient nonamenability conflict for a common-square middle set."""
from prior_audit import F,relator,clean,inv
from itertools import permutations,combinations
from math import gcd
from functools import reduce

def times(g,h):
    a,b=g;c,d=h
    return a+(-c if b%2 else c),b+d
def inverse(g):
    a,b=g
    return (a if b%2 else -a,-b)
def det(g,h):return g[0]*h[1]-g[1]*h[0]

def obstruction(eqs):
    # The three formal B generators represent b1, b2, b3.
    B=[b'']+[bytes([F+i]) for i in (1,2,3)]
    w,z=bytes([F+4]),bytes([F+5])
    def frames():
        for base,x,y,d in permutations(range(4)):
            U,V,W=[clean(inv(B[base])+B[i]) for i in (x,y,d)]
            if x<y and all(relator(inv(W)+s+s) in eqs for s in (U,V)):
                yield {base:(0,0),x:(0,1),y:(1,1),d:(0,2)}
            if all(relator(inv(W)+s) in eqs for s in (U+V,inv(U)+inv(V))):
                # W=U V=U^-1 V^-1, so U and V^-1 have equal squares.
                yield {base:(0,0),x:(0,1),y:(1,-1),d:(-1,0)}
    for points in frames():
        coords={F+i:times(inverse(points[0]),points[i]) for i in range(1,4)}
        coords.update({2*F-i:inverse(a) for i,a in list(coords.items())})
        def at(s):
            out=(0,0)
            for c in s:out=times(out,coords[c])
            return out
        pivots=[]
        for s in sorted(eqs,key=len):
            if (s+inv(s)).count(z)==1:
                q=s if z in s else inv(s)
                a,b=q.split(z)
                pivots.append(inv(b+a))
        for val in pivots:
            same=[];opp=[]
            for s in eqs:
                q=clean(s.replace(z,val).replace(inv(z),inv(val)))
                if not q:continue
                if (q+inv(q)).count(w)==0:
                    if at(q)!=(0,0):return 'collapse'
                    continue
                if (q+inv(q)).count(w)!=2:continue
                if w not in q:q=inv(q)
                j=q.index(w)
                right=q[j+1:]+q[:j]
                if w in right:
                    a,b=right.split(w)
                    same.append((a,inv(b)))  # w a w = b^-1
                else:
                    a,b=right.split(inv(w))
                    opp.append((a,inv(b)))   # w a w^-1 = b^-1
            for u,b in same:
                # t = w u, t^2 = b u = v. Thus t commutes with v.
                v=at(b+u)
                if v==(0,0):return 'torsion'
                pairs=[(v,v)]
                for a,h in same:
                    # t (u^-1 a) t^-1 = h b^-1
                    pairs.append((at(inv(u)+a),at(h+inv(b))))
                for a,h in opp:
                    pairs.append((at(inv(u)+a+u),at(h)))
                # Conjugate a second time.
                pairs += [(j,times(times(v,i),inverse(v))) for i,j in pairs]
                even=[]
                for i,j in pairs:
                    if i[1]%2 or j[1]%2:
                        i,j=times(i,i),times(j,j)
                    even.append(((i[0],i[1]//2),(j[0],j[1]//2)))
                # A rank-two source spanning the full lattice suffices.
                if reduce(gcd,(det(i,k) for (i,j),(k,l) in combinations(even,2)),0)==1:
                    return 'lattice'
                for (i,j),(k,l) in combinations(even,2):
                    if bool(det(i,k))!=bool(det(j,l)):return 'rank'
                    if det(i,k):continue
                    if any(i[a]*l[b]!=k[a]*j[b] for a in range(2) for b in range(2)):return 'dependent'
                for (i,j),(k,l),(m,n) in combinations(even,3):
                    if any(det(i,k)*n[b]+det(k,m)*j[b]+det(m,i)*l[b] for b in range(2)):return 'linear'
    return None
