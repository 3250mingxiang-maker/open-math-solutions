"""Rebuild torus computations, using dual lattices and integer elimination.
No imports from the manuscript. For E7 and E8 see also weyl_classes.py."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from independent_audit import R, T, Q, gcd, lcm, prod, pp, fac, div, phi, small, partitions, signedtypes, cache, sy, json, Counter
from math import isqrt
from itertools import combinations,product
raw=json.loads((R/'weyl.json').read_text())
X=sy.Symbol('X')
@cache
def P(i):return sy.Poly(sy.cyclotomic_poly(i,X),X)
@cache
def psi(i,q):return int(P(i).eval(q))
def diagonals(A):
    """Euclidean diagonalization. Divisibility ordering is unnecessary for
    kernel sizes, group orders and exponents (use LCM of all diagonal entries)."""
    a=[list(map(int,row)) for row in A.tolist()]
    d=[]
    while a:
        n=len(a)
        while True:
            _,i,j=min((abs(z),i,j) for i,row in enumerate(a) for j,z in enumerate(row) if z)
            a[0],a[i]=a[i],a[0]
            for row in a:row[0],row[j]=row[j],row[0]
            h=a[0][0]
            for i in range(1,n):
                k=a[i][0]//h
                if k:a[i]=[x-k*y for x,y in zip(a[i],a[0])]
            for j in range(1,n):
                k=a[0][j]//h
                if k:
                    for row in a:row[j]-=k*row[0]
            if not any(a[0][1:]) and not any(r[0] for r in a[1:]):break
        d.append(abs(h))
        a=[row[1:] for row in a[1:]]
    return tuple(d)
@cache
def classes(g):
    n=int(g[-1]);I=sy.eye(n);C=2*I
    if g[0]=='E' or g in ['3D4','2E6']:
        edges=[(0,2),(1,2 if n==4 else 3)]+[(j,j+1) for j in range(2,n-1)]
    else:edges=[(j,j+1) for j in range(n-1)]
    for i,j in edges:C[i,j]=C[j,i]=-1
    if g in ['2F4','F4']:C[2,1]=-2
    if g=='G2':C[1,0]=-3
    # Act directly on fundamental weights for all simply laced cases.
    S=[I-C[:,i]*I[i,:] if C==C.T else I-I[:,i]*C[i,:] for i in range(n)]
    graph=I
    if g=='3D4':graph=I[:,[3,0,2,1]]
    if g=='2E6':graph=-I
    if g=='2F4':graph=sy.Matrix([[0,0,0,1],[0,0,1,0],[0,2,0,0],[2,0,0,0]])
    data=raw['E6' if g=='2E6' else g]
    total=sum(a for a,b,c in data)
    r=[]
    for size,o,word in data:
        A=graph
        for i in reversed(word):
            for j in ([i-1] if i else (range(n) if g=='E7' else reversed(range(n)))):A=S[j]*A
        if g!='2F4':
            assert A**(2*o if g=='2E6' else o)==I
            f=sy.Poly(A.charpoly(X).as_expr(),X)
            typ=[]
            for p,k in f.factor_list()[1]:
                degree=next(i for i in range(1,61) if P(i)==p)
                typ.extend([degree]*k)
            if g!='2E6':assert lcm(*typ)==o
        else:
            assert A**o==I*2**(o//2)
            typ=[]
        r.append((Q(size,total),tuple(sorted(typ)),A))
    return r
@cache
def tori(g,q):
    rows=[]
    for w,D,A in classes(g):
        S=(isqrt(q//2) if g=='2F4' else q)*A-sy.eye(A.rows)
        h=diagonals(S)
        if D:assert prod(h)==prod(psi(i,q) for i in D)
        else:assert prod(h)==abs(S.det())
        h=tuple(a for a in h if a!=1)
        rows.append((w,h,prod(h)))
    return rows
def avoid(g,q,ms):
    # Evaluate the union by grouping surviving divisors in the divisibility
    # lattice; for a single exponent count roots directly.
    ans=0
    for w,h,N in tori(g,q):
        e=lcm(*h)
        M={gcd(m,e) for m in ms}
        if e in M:continue
        terms={1}
        for m in M:terms|={gcd(a,m) for a in terms}|{m}
        killed=0
        coeff={}
        for a in sorted(terms,reverse=True):
            c=1-sum(b for d,b in coeff.items() if d%a==0)
            if c:
                coeff[a]=c
                killed+=c*prod(gcd(a,x) for x in h)
        ans+=w*Q(N-killed,N)
    return ans
def template(g):
    return [frozenset(D) for w,D,A in classes(g)]
def orth(n,sign):
    ans=set()
    for p,w in signedtypes(sign,n):
        t=set()
        for j,b in p:
            if b:t.update(set(div(2*j))-set(div(j)))
            else:t.update(div(j))
        ans.add(frozenset(t))
    return ans
def exponent(s,q):return prod(psi(d,q) for d in s)
def templates():
    W=classes('E8')
    for label,temp,target,binary in [
      ('D8',orth(8,'+'),'292699549/962530842','5242667126744823208/15460717971368871747'),
      ('E7A1',[s|{u} for s in template('E7') for u in (1,2)],'956410328383/3149882180445','1237168130166375772/4279134244044134475')]:
        exact=avoid('E8',2,[exponent(s,2) for s in temp])
        v=0
        for w,D,A in W:
            J=set(D)-{1,2}
            if all(J-s for s in temp):v+=w*prod(1-Q(1,small(d)) for d in J)
        assert v==Q(target)>T and exact==Q(binary)>T
        print('E8 templates',label,v,exact)
    assert avoid('E6',2,[exponent(s|{1},2) for s in orth(5,'+')])==Q(582931,1853397)
    for g,e,sign in [('E6',9,'+'),('2E6',18,'-')]:
        assert not any({3,6}<=s or e in s or 12 in s for s in orth(5,sign))
        C=Counter()
        for w,D,A in classes(g):
            ok=[s<=set(D) for s in [{e},{12},{3,6}]]
            assert sum(ok)<=1
            if any(ok):C[ok.index(True)]+=w
        assert [C[i] for i in range(3)]==[Q(1,9),Q(1,12),Q(1,8)]
    f=min(avoid('F4',q,[6*exponent(s,q) for s in orth(4,'+')]) for q in range(3,19) if pp(q))
    assert f==Q(735359,2633582)>T
    assert avoid('2F4',8,[2184])==Q(34485416,51723225)>T
    print('Small exceptional templates, F4 and Ree OK')
def support():
    r={3,4,6,8,12}
    e=r|{5,9};u=r|{10,18}
    sets={'G2':[set()],'3D4':[{3},{6}],'F4':[{3,6,12},{3,6},{4,6,12}],
       'E6':[r,{3,4,5,6},{3,4,6,9},{3,4,6,12}],
       '2E6':[r,{3,4,6,10},{3,4,6,18},{3,4,6,12}],
       'E7':[set(range(3,9)),{3,4,6,8,10,14},e,u,{3,4,5,6,8,10},{3,4,6,7,14},r],
       'E8':[set(range(3,10)),{3,4,6,8,10,14,18},{3,4,6,8,12,16,24},{3,4,6,8,9,12,18,24},
             {3,4,5,6,8,10,12,20},set(range(3,9))|{10,12},e,u,r]}
    sets['E8'] += [s|{3,4,6} for s in template('E8')]
    sets['E8'] += [{3,4,6}|set().union(*(div(2*j) for j in p)) for p in partitions(8)]
    assert len(sets['E8'])==143
    for g,s in sets.items():
        v=min(sum(w*(1-Q(1,prod(small(i) for i in set(D)-A-{1,2}))) for w,D,B in classes(g)) for A in s)
        print('support',g,len(s),v)
        assert v>T
def fixed():
    # Reconstruct automorphism orders, including the graph and field actions
    # for U3(8), the special L2(9) isomorphism and triality.
    def a(n,q,sg=1):return prod(q**j-sg**j for j in range(2,n+1))*q**comb2(n)
    def comb2(n):return n*(n-1)//2
    def sz(q):return q*q*(q*q+1)*(q-1)
    def psls(k):
        return {i:int(next(iter(sy.factorint(i).values())))*i*(i-1)*(i+1) for i in range(4,k+1) if pp(i)}
    L=psls(2624)
    common=[2*17971200,3**6*a(3,3)]+[L[i] for i in (8,11,13,19)]
    trial=2**12*(2**8+2**4+1)*63*3
    U=6*a(3,8,-1)
    spec={
        'G2':(7,256,[6048*2,8*168,L[8],L[13]],150),
        'F4':(3,300,[3*trial,27*a(3,3)]+[L[i] for i in (8,13,17,25,27)],502),
        'E6':(2,64,common+[95040,50232960],199),'2E6':(2,64,common,152),
        'E7':(2,128,[95040,44352000,145926144000,12096,U,2*443520]+list(psls(37).values()),833),
        'E8':(2,256,list(L.values())+[fac(18),1440,5040,7920,2*95040,175560,2*604800,2*50232960,
            90745943887872000,2*a(3,3),4*a(3,4),2*a(3,3,-1),4*a(3,4,-1),U,2*25920,3*sz(8),
            2*a(3,5),2*a(4,5),5**4*24*624,5*sz(32),3*trial,2*17971200,
            125*a(3,5),2**15*a(5,2),60*720*2,2**9*3*15*63,6*174182400,2*4245696,2*a(4,3)],16830)}
    for g,(a0,b,ms,num) in spec.items():
        n=int(g[-1])
        maxz={'E6':3,'2E6':3,'E7':2}.get(g,1)
        c=sum(w for w,D,A in classes(g) if len(D)==len(set(D)) and any(
          abs(sy.Matrix.hstack(*[(A**i)[:,j] for i in range(n)]).det())==1 for j in range(n)))
        # On dual lattices the coordinate-vector test may have different
        # success. Use the root lattice (dual dual) if needed.
        if c*(1-Q(maxz*max(ms),(b-1)**n))<=T:
            c=0
            for w,D,A in classes(g):
                A=A.inv().T
                if len(set(D))==len(D) and any(abs(sy.Matrix.hstack(*[(A**i)[:,j] for i in range(n)]).det())==1 for j in range(n)):c+=w
        assert c*(1-Q(maxz*max(ms),(b-1)**n))>T,(g,c)
        count=0;low=(Q(1),)
        for q in range(a0,b):
            if not pp(q):continue
            H=tori(g,q)
            z0=gcd(maxz,q+1 if g=='2E6' else q-1)
            den=lcm(*(w.denominator*N for w,h,N in H))
            E=lcm(*(x for w,h,N in H for x in h))
            # Group repeated tori only by their diagonal entries.
            K=Counter()
            for w,h,N in H:K[tuple(sorted(h))]+=int(w*den/N)
            assert sum(u*prod(h) for h,u in K.items())==den
            tests={gcd(E,z0*m) for m in ms}
            count+=len(tests)
            for m in tests:
                y=1-Q(sum(u*prod(gcd(x,m) for x in h) for h,u in K.items()),den)
                low=min(low,(y,q,m))
        print('fixed',g,len(ms),count,'min',low,'cyclic certificate',c,flush=True)
        assert count==num and low[0]>T,(g,count,low)
    assert len(ms)==443 and low[0]==Q(1739045376746355153,3594825929850812147)
def subfields():
    for g in ['G2','3D4','F4','E6','2E6','E7','E8']:
        h={'E6':9,'2E6':9,'E7':4}.get(g,1)
        tests=[]
        for q in range(4,64):
            if not pp(q):continue
            p,a=next(iter(sy.factorint(q).items()))
            for b in sy.factorint(a):
                if g=='2E6' and b==2:continue
                r=p**(a//b)
                for k in ([g,'2E6'] if b==2 and g=='E6' else [g]):
                    ms=[h*exponent(s,r) for s in template(k)]
                    tests.append(avoid(g,q,ms))
        assert min(tests)>T
        print('subfields',g,len(tests),min(tests),flush=True)
if __name__=='__main__':
    assert __debug__
    support()
    templates()
    subfields()
    fixed()

