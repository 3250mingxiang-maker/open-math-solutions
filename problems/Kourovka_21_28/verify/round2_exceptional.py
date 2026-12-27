"""Finite inequalities for exceptional simple groups. Run with assertions enabled."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from weyl import *
from round2_classical import signed_partitions
from alternating import partitions
from projections import projection_checks
from exceptional_orders import fixed_rows,subfields
from sympy import expand, cancel, fraction

def bc(n,sign):
    return {frozenset(d for j,b in s for d in exps(j,b)) for s in signed_partitions(n)
            if sum(b for j,b in s)%2==sign}

def class_sizes(g):
    # Traverse the conjugation orbits of the matrices themselves. Multiplication
    # by a common scalar does not affect this computation for the Ree coset.
    C=cartan(g)
    n=C.rows
    I=eye(n)
    S=[(I-I[:,j]*C[j,:]).tolist() for j in range(n)]
    S=[tuple(tuple(int(x) for x in row) for row in M) for M in S]
    # Conjugation is sparse. Compute a list of linear forms once per generator.
    forms=[[[ (n*k+l,Sj[i][k]*Sj[l][j]) for k in range(n) for l in range(n)
                if Sj[i][k] and Sj[l][j]] for i in range(n) for j in range(n)] for Sj in S]
    def apply(M,fs):
        return tuple(sum(m*M[i] for i,m in f) for f in fs)
    seen=set()
    for (w,ds,A),(size,_,_) in zip(weyl(g),db[g],strict=True):
        M=tuple(int(x) for x in A)
        assert M not in seen
        todo=[M];seen.add(M)
        for B in todo:
            for fs in forms:
                N=apply(B,fs)
                if N not in seen:seen.add(N);todo.append(N)
        assert len(todo)==size,(g,ds,len(todo),size)
    assert len(seen)==sum(size for size,_,_ in db[g])
    print('conjugation orbits',g,len(seen),'matrices')

def data_check():
    # Rational maximal tori have total count q^(2N). Check the order identity
    # at enough points to determine it after clearing all denominators.
    degrees={'G2':[2,6],'F4':[2,6,8,12],'E6':[2,5,6,8,9,12],
             'E7':[2,6,8,10,12,14,18],'E8':[2,8,12,14,18,20,24,30]}
    for g in ['G2','3D4','F4','E6','2E6','E7','E8','2F4']:
        n=int(g[-1])
        rows=weyl(g)
        if g in ('G2','3D4','F4','2F4','E6'):class_sizes(g)
        assert sum(w for w,_,_ in rows)==1
        if g=='2F4':
            # z=sqrt(q/2). Verify every individual torus polynomial.
            z=x;q=2*z*z;t=2*z
            a,b=q+t+1,q-t+1
            c,d=q*q+q+1+t*(q+1),q*q+q+1-t*(q+1)
            values=[(q-1)**2,(q-1)*a,q*q-1,c,d,(q-1)*b,q*q+1,q*q-q+1,(q+1)**2,a*a,b*b]
            for (_,_,A),h in zip(rows,values,strict=True):
                det=expand((z*A-eye(4)).det())
                assert det==expand(h) or det==-expand(h)
                if h in (c,d):
                    X=z*A-eye(4)
                    minors={expand(X.minor(i,j)) for i,j in product(range(4),repeat=2)}
                    assert -1 in minors or any(expand(f+1) in minors for f in minors)
            assert cancel(sum(w/h for (w,_,_),h in zip(rows,values))-
                          q**12/((q**6+1)*(q**4-1)*(q**3+1)*(q-1)))==0
        else:
            for q in range(2,3+n*len(rows)+250):
                if g=='3D4':D=(q*q-1)*(q**6-1)*(q**8+q**4+1);N=12
                else:
                    deg=degrees['E6' if g=='2E6' else g]
                    D=prod(q**d-(-1 if g=='2E6' and d%2 else 1) for d in deg)
                    N=sum(d-1 for d in deg)
                assert D*sum(w/prod(cyclo(q,e) for e in ds) for w,ds,_ in rows)==q**N
        print('torus identity',g,len(rows))

def check_inventory(rows):
    # Signed factors j and -j stand for q^j-1 and q^j+1.
    # For triality q^8+q^4+1=(q^12-1)/(q^4-1). In F4 the division matters.
    def A(n,s=1):return [i*s**i for i in range(2,n+2)]
    def D(n,s=1):return list(range(2,2*n,2))+[s*n]
    def field(L,b):return [b*i for i in L]
    def degrees(L):return {d for i in L for d in exps(abs(i),i<0) if d>=3}
    G2=[2,6];F4=[2,6,8,12];trial=[2,6,12]
    E=lambda s:[2,5*s,6,8,9*s,12]
    cases={
        'G2':[[2,2]],
        '3D4':[A(2,s)+[3*s] for s in (1,-1)],
        'F4':[[2,6,12],G2+[2],[-6,4,-3]]+[A(2,s)*2 for s in (1,-1)],
        'E7':[D(6)+[2],D(5)+[2],A(6),A(5)+[2],A(2)+A(4),A(7),A(7,-1),
              A(5,-1)+A(2,-1),E(1),E(-1),D(4)+[2]*3,trial+[6],[14],
              F4+[2],G2+[2,4,6],[2]*7,[2,4]],
        'E8':[A(8),A(8,-1),E(1)+A(2),E(-1)+A(2,-1),D(7),A(7),D(5)+A(2),
              field(trial,2),F4+G2,[2]+field(G2,2),[2,4]]
    }
    for s in (1,-1):
        g='E6' if s==1 else '2E6'
        cases[g]=[F4,[2,4,6,8],D(4),D(4,-1),trial+[3*s],A(5,s)+[2],
                  A(2,s)*3,field(A(2),2)+A(2,-s),field(A(2,s),3),A(2,s)+G2]
        if s==1:cases[g].append(A(4)+[2])
        for j in range(1,5):
            cases['E8'].append(field(A(2,s),j))
            if j<=2:cases['E8'] += [field(A(4,s),j),field(D(4,s),j)]
    for g,L in cases.items():
        for factors in L:
            need=degrees(factors)
            if g=='F4' and factors==trial:
                need=degrees([2,6])|(degrees([12])-degrees([4]))
            if g in ('E6','2E6','E7','E8'):need|={3,4,6}
            assert any(need<=set(S) for S in rows[g]),(g,factors,need)
        print('group-order support checks',g,len(L))

def support():
    R=[3,4,6,8,12]
    E=[3,4,5,6,8,9,12];U=[3,4,6,8,10,12,18]
    rows={
        'G2':[[]],
        '3D4':[[3],[6]],
        'F4':[[3,6,12],[3,6],[4,6,12]],
        'E6':[[3,4,6,9],R,[3,4,5,6],[3,4,6,12]],
        '2E6':[[3,4,6,18],R,[3,4,6,10],[3,4,6,12]],
        'E7':[[3,4,5,6,7,8],[3,4,6,8,10,14],E,U,[3,4,5,6,8,10],[3,4,6,7,14],R],
        'E8':[[3,4,5,6,7,8,9],[3,4,6,8,10,14,18],[3,4,6,8,12,16,24],
              [3,4,6,8,9,12,18,24],[3,4,5,6,8,10,12,20],[3,4,5,6,7,8,10,12],E,U,R]}
    check_inventory(rows)
    rows['E8'] += [sorted({3,4,6}|set(ds)) for _,ds,_ in weyl('E8')]
    rows['E8'] += [sorted({3,4,6}|{d for j in p for d in divisors(2*j) if d>=3}) for p in partitions(8)]
    for g,L in rows.items():
        for S in L:
            assert 6 in S or g in ['3D4','G2']
        v=min((prim(g,S),S) for S in L)
        assert v[0]>T,(g,v)
        print('support',g,len(L),'min',v)

def templates():
    bounds={}
    def sieve(g,q,sets,c=1):
        return exc(g,q,[c*prod(cyclo(q,e) for e in s) for s in sets])
    for label,A in [('D8',bc(8,0)),('E7A1',[set(ds)|{k} for _,ds,_ in weyl('E7') for k in (1,2)])]:
        v=F(0)
        for w,ds,_ in weyl('E8'):
            t=set(ds)-{1,2}
            if not any(t<=s for s in A):v+=w*prod(1-F(1,firstprime(e)) for e in t)
        u=sieve('E8',2,A)
        assert min(v,u)>T
        bounds['E8',label]=min(u,v)
        print('E8',label,'q>=3',v,'binary',u)
    A=[s|{1} for s in bc(5,0)]
    v=sieve('E6',2,A)
    assert v>T
    bounds['E6','D5binary']=v
    print('E6 D5 binary',v)
    for g,e,sign in [('E6',9,0),('2E6',18,1)]:
        assert all(not {3,6}<=s and e not in s and 12 not in s for s in bc(5,sign))
        assert [sum(w for w,ds,_ in weyl(g) if s<=set(ds)) for s in [{e},{12},{3,6}]]==[F(1,9),F(1,12),F(1,8)]
        assert all(sum(s<=set(ds) for s in [{e},{12},{3,6}])<=1 for _,ds,_ in weyl(g))
        v=F(18,19*9)+F(12,13*12)+F(6,7*8)*F(10,11)
        assert v>T
        bounds[g,'D5']=v
        print(g,'D5 q>=3',v)
    A=bc(4,0)
    assert all(any(s<=t for t in [{1,2,4},{1,3},{2,6}]) for s in A)
    v=min((sieve('F4',q,A,6),q) for q in range(3,19) if is_prime_power(q))
    for d in (3,6):assert (F(1,12),(1,2,d)) in cyclic('F4')
    tail=F(16,17*8)+F(12,13*12)+F(1,6)*(F(6,7)-F(6,18))
    assert min(v[0],tail)>T
    print('F4 D4.S3',v,'tail',tail)

    bounds['F4','D4']=min(v[0],tail)
    return bounds

def low_checks():
    assert F(1,2)*(1-F(30,120))>T
    assert F(1,2)*(1-F(2*27,27**2-1))>T
    # Both G2 reflection tori are cyclic.
    for w,ds,A in weyl('G2'):
        if ds==(1,2):
            assert any(abs(Matrix.hstack(Matrix(h),A*Matrix(h)).det())==1 for h in [(1,0),(0,1),(1,1)])
    assert (F(1,4),(1,2,3)) in cyclic('3D4')
    assert F(1,4)*(F(12,13)+1-F(3,8))>T
    q=x+4
    a=q*q+q+1;b=q*q-q+1;c=q**4-q*q+1
    f=(6*(c-1)/c+(q**4+2*q**3-q**2-2*q)/a**2+(q**4-2*q**3-q**2+2*q)/b**2)/24
    P,Q=fraction(cancel(f-F(29,100)))
    assert all(k>0 for k in Poly(P,x).all_coeffs()) and all(k>0 for k in Poly(Q,x).all_coeffs())
    print('3D4 regular q>=4 exceeds 29/100')
    assert F(1,6)*(F(6,7)+F(12,13))>T
    assert F(1,4)*F(4,5)+F(1,6)*F(12,13)>T
    v=exc('2F4',8,[2184])
    assert v>T
    print('Ree PGL2(13)',v)
if __name__=='__main__':
    assert __debug__
    data_check()
    projection_checks()
    support()
    templates()
    low_checks()
    subfields()
    fixed_rows()
