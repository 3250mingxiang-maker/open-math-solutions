"""Independent root and projection tests on the decisive small fields.
Reconstruct the roots and the image in S3 or C2 without the candidate.
Use character values on all points for q=3. Run with python -B roots_audit.py.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from exceptional_audit import classes, raw, sy, Q, T, pp, gcd, lcm, prod, psi
from itertools import product
from collections import Counter
from functools import cache
@cache
def system(g):
    n=int(g[-1])
    I=sy.eye(n)
    C=I*2
    for i,j in ([(0,2),(1,2),(2,3)] if g=='3D4' else [(i,i+1) for i in range(n-1)]):
        C[i,j]=C[j,i]=-1
    if g=='F4':C[2,1]=-2
    if g=='G2':C[1,0]=-3
    # Diagonal symmetrizers computed by the ratio of opposing Cartan entries.
    if g=='F4':length=[2,2,1,1]
    elif g=='G2':length=[3,1]
    else:length=[1]*4
    gram=sy.diag(*length)*C
    assert gram==gram.T
    # Grow all roots at once, then partition them by squared Euclidean length.
    R={tuple(I[:,j]) for j in range(n)}
    left=list(R)
    while left:
        v=sy.Matrix(left.pop())
        for j,k in enumerate(C*v):
            x=tuple(v-I[:,j]*k)
            if x not in R:R.add(x);left.append(x)
    assert len(R)=={'G2':12,'F4':48,'3D4':24}[g]
    plus=[sy.Matrix(x) for x in R if min(x)>=0]
    assert len(plus)*2==len(R)
    return C,plus,gram,length
def rho(g,word,b):
    C,R,B,l=system(g)
    kept=[i for i,k in enumerate(l) if k==b]
    # Products of simple transpositions acting on 2 or 3 letters
    row=tuple(range(1+len(kept)))
    for d in word:
        for j in ([d-1] if d else range(C.rows)):
            if j in kept:
                k=kept.index(j)
                row=tuple(k+1 if i==k else k if i==k+1 else i for i in row)
    return int(all(i!=v for i,v in enumerate(row)))
def tests(g,b,cos,q,enumerate_points=False):
    C,R,B,l=system(g);n=C.rows
    if g=='3D4':R=[C*v for v in R] # fundamental weight coordinates
    else:R=[v for v in R if (v.T*B*v)[0]==2*b]
    m=2 if g=='G2' else 1
    mass=bound=exact=Q(0);rows=[]
    for (w,D,A),(_,_,word) in zip(classes(g),raw[g]):
        if g=='3D4':
            if 1 in D or 2 in D: continue
        elif rho(g,tuple(word),b)!=cos:continue
        mass+=w
        X=q*A-sy.eye(n);M=abs(int(X.det()))
        Y=X.adjugate()
        # Each column gives a character, evaluated on generators of the
        # dual quotient. Equal cyclic subgroups by a Bezout coefficient.
        def same(a,h,d):
            mult=0;t=d
            for x,y in zip(a,h):
                u,v,s=sy.gcdex(t,x) if x else (1,0,t)
                mult=(int(u)*mult+int(v)*y)%d
                t=int(s)
                if t==1:break
            return gcd(mult,d)==1 and all((mult*x-y)%d==0 for x,y in zip(a,h))
        seen=[];loss=Q(0)
        Z=Y*sy.Matrix.hstack(*R)*m
        for j in range(Z.cols):
            v=tuple(int(x)%M for x in Z[:,j])
            k=gcd(M,*v)
            a=tuple(x//k for x in v)
            d=M//k
            if any(d==e and same(a,h,d) for e,h in seen):continue
            seen.append((d,a));loss+=Q(1,d)
        bound+=w*max(0,1-loss)
        if enumerate_points:
            # Sum the full cyclic subgroup of each generator successively.
            points={(0,)*n}
            for i in range(n):
                r=tuple(int(x)%M for x in Y[i,:]);e=M//gcd(M,*r)
                points={tuple((x+k*y)%M for x,y in zip(v,r)) for k in range(e) for v in points}
                if len(points)==M:break
            assert len(points)==M
            vecs=[tuple(map(int,a)) for a in R]
            hits=sum(all((m*sum(x*y for x,y in zip(v,a)))%M for a in vecs) for v in points)
            exact+=w*Q(hits,M)
            rows.append((D,hits,M))
    if g=='3D4':assert mass==Q(1,3)
    else:assert mass==(Q(1,2) if g=='G2' else Q(1,3))
    if enumerate_points:assert bound<=exact
    return bound,exact,rows
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for g,a,y,c,ans in [('G2',7,32,0,'1751/5472'),('G2',7,32,1,'1403/4128'),('F4',3,150,1,'22247/79716')]:
        vals=[]
        for q in range(a,y):
            if not pp(q):continue
            for b in set(system(g)[3]):
                z,w,r=tests(g,b,c,q,q==a)
                vals.append((z,q,b))
                if q==a:print('direct enumeration',g,q,'root norm squared',2*b,'coset',c,'exact',w,'lower',z,flush=True)
        assert min(vals)[0]==Q(ans)>T
        print('projection',g,c,len(vals),min(vals),flush=True)
    u,v,rows=tests('3D4',1,0,3,True)
    assert sorted((h,t) for d,h,t in rows)==[(24,49),(72,73),(120,169)]
    assert v==Q(179280,604513)>T
    print('triality',rows,v)
    x=sy.Symbol('x');q=4+x
    A=q**4-q**2+1;B=(q*q+q+1)**2;C=(q*q-q+1)**2
    poly=sy.Poly(100*(6*(A-1)*B*C+q*(q+2)*(q*q-1)*A*C+q*(q-2)*(q*q-1)*A*B)-24*29*A*B*C,x)
    assert min(poly.all_coeffs())>0
    print('triality tail positive',poly.all_coeffs())

