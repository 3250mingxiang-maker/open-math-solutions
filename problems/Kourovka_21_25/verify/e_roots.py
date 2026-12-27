"""Exact Weyl group calculations in the simply connected E types."""
from math import prod
import numpy as np
import sympy as sp

DEG={6:(2,5,6,8,9,12),7:(2,6,8,10,12,14,18),8:(2,8,12,14,18,20,24,30)}

def system(n):
    I=np.eye(n,dtype=np.int64)
    C=I*2
    for j in range(1,n):
        i=j-1 if j<n-1 else 2
        C[i,j]=C[j,i]=-1
    S=[I-I[:,i:i+1]@C[i:i+1,:] for i in range(n)]
    roots={tuple(v) for v in I}
    stack=list(roots)
    for v in stack:
        for g in S:
            y=tuple(g@v)
            if y not in roots:roots.add(y);stack.append(y)
    R=np.array(sorted(roots),dtype=np.int64)
    assert len(R)=={6:72,7:126,8:240}[n]
    assert np.all(np.sum((R@C)*R,axis=1)==2)
    return C,S,R

def ds(n):
    return {d:sum(a%d==0 for a in DEG[n]) for d in range(1,31) if any(a%d==0 for a in DEG[n])}

def element(S,word):
    a=np.eye(len(S),dtype=np.int64)
    for i in word:a=a@S[int(i)]
    return a

X=sp.symbols('x')
def word(n,d):
    if n==6:
        if d==2:return '024135'*6
        if 12%d==0:return '012345'*(12//d)
        return {5:'01245'*2,8:'01235',9:'40442501451530121000452531002351054305145103204434'}[d]
    if n==7:
        if 18%d==0:return '0123456'*(18//d)
        return {7:'012345',14:'0123456'*9+'012345',4:'012346'*3,12:'012346',8:'012356',5:'012456'*3,10:'123456'}[d]
    if 30%d==0:return '01234567'*(30//d)
    if 24%d==0:return '30101440433034162363717167612744567634435670576760'*(24//d)
    return {9:'0123457'*2,18:'0123457',7:'0234567'*2,14:'25470036206043104352275321034451360710452100523251',20:'13272671740302210512447226564456420201025004070065'}[d]

def centralizer(C,R,w,d,Z):
    # Scaled projection onto the perpendicular to the subsystem, rows represent roots.
    n=len(C)
    I=sp.eye(n)
    if len(Z):
        U=sp.Matrix(Z).T.columnspace()
        U=sp.Matrix.hstack(*U)
        A=sp.Matrix(C)
        I-=U*(U.T*A*U).inv()*U.T*A
    scale=sp.ilcm(*(x.q for x in I))
    assert scale<=64
    # The pointwise stabilizer of the complement is the subsystem Weyl group.
    # A commuting map takes the scaled projected roots to themselves.
    p=np.unique(R@np.array(I*scale,dtype=np.int64).T,axis=0)
    z=len(p)
    # matrices of <w^i v,u> on projected roots
    vals=[]
    curr=p
    for j in range(d):
        vals.append(curr@C@p.T)
        curr=curr@w.T
    assert np.array_equal(curr,p)
    B=np.stack(vals)
    poss=(np.diagonal(B,axis1=1,axis2=2)[:,:,None]==np.diagonal(B,axis1=1,axis2=2)[:,None,:]).all(axis=0)
    a=1
    while True:
        c=poss.sum(axis=1)
        assert min(c)>0
        if max(c)==1:break
        i=int(np.argmin(np.where(c>1,c,z+1)))
        a*=int(c[i])
        poss &= (B[:,:,i,None]==B[:,None,:,i]).all(axis=0)
    return a

def root_test(C,R,w,d):
    """Precompute the action of x*w, reduced modulo Phi_d(x)."""
    from math import lcm
    n=len(C)
    I=np.eye(n,dtype=np.int64)
    assert np.array_equal(w.T@C@w,C) and np.array_equal(np.linalg.matrix_power(w,d),I)
    phi=sp.Poly(sp.cyclotomic_poly(d,X),X,domain=sp.QQ)
    ph=int(phi.degree())
    # Test rational projections and ensure their nonvanishing mod all relevant primes.
    ps=[sp.Poly(X**j,X,domain=sp.QQ)%phi for j in range(d)]
    U=np.array([[int(f.nth(i)) for i in range(ph)] for f in ps],dtype=np.int64)
    T=np.stack([R@C@np.linalg.matrix_power(w,j) for j in range(d)])
    L=np.einsum('jab,ji->abi',T,U)
    den=1
    zero=[]
    for b,row in zip(R,L):
        if not row.any():
            zero.append(b)
            continue
        cur=phi
        for r in row:
            if not r.any():continue
            f=sp.Poly.from_list(list(map(int,r[::-1])),X,domain=sp.QQ)
            u,v,g=sp.gcdex(cur,f)
            assert cur*u+f*v==g
            for e in u.all_coeffs()+v.all_coeffs():den=lcm(den,int(e.q))
            cur=g
            if g.is_one:break
        assert cur.is_one
    return np.array(zero,dtype=np.int64),den

def folded(C,S,R,w):
    I=np.eye(6,dtype=np.int64)
    assert np.array_equal(w,-I[:,[4,3,2,1,0,5]])
    gens=[S[0]@S[4],S[1]@S[3],S[2],S[5]]
    def product(t):
        a=I
        for i in t:a=a@gens[int(i)]
        return a
    u,v=product('01'),product('21021232102123')
    assert all(np.array_equal(z@w,w@z) and np.array_equal(z@z@z,I) for z in (u,v))
    assert np.array_equal(u@v,v@u)
    elts=[x@y for x in (I,u,u@u) for y in (I,v,v@v)]
    assert len({x.tobytes() for x in elts})==9
    from itertools import product as tuples
    A=np.array(list(tuples(range(3),repeat=6)),dtype=np.int64)
    A=A[np.all((A@w.T+A)%3==0,axis=1)]
    assert len(A)==81
    fixed=np.ones(len(A),dtype=bool)
    for z in elts[1:]:
        f=np.all((A@z.T-A)%3==0,axis=1)
        assert f.sum()==9
        fixed &= f
    assert fixed.sum()==3
    print('E6 d=2: commuting order-three pair, fixed counts 9 and 3.')

def evaluate():
    from small_profiles import factor
    data={}
    for n in DEG:
        C,S,R=system(n)
        for d,a in ds(n).items():
            w=element(S,word(n,d))
            if n==6 and d==2:folded(C,S,R,w)
            if d<=2 and n>6:assert np.array_equal(w,(-1)**(d+1)*np.eye(n,dtype=np.int64))
            if n==8 and d==4:assert np.array_equal(w@w,-np.eye(n,dtype=np.int64))
            Z,den=root_test(C,R,w,d)
            phi=sp.cyclotomic_poly(d,X)
            det=(sp.eye(n)*X-sp.Matrix(w)).det(method='domain-ge')
            assert sp.rem(det,phi**a,X)==0 and sp.rem(det,phi**(a+1),X)!=0
            rest=sp.cancel(det/phi**a)
            b=prod(DEG[n]) if d==1 or (d==2 and n>6) else centralizer(C,R,w,d,Z)
            bad=[r for r in factor(den) if (r-1)%d==0 and r>2]
            assert not bad
            rank=sp.Matrix(Z).rank() if len(Z) else 0
            assert (len(Z),rank) in ((0,0),(2,1),(6,2),(6,3))
            assert rank+int(sp.totient(d))*a<=n
            print(n,d,a,'rest',rest,'roots',len(Z),'rank',rank,'den',den,'weyl',b,flush=True)
            data[n,d]=(a,rest,len(Z),rank,b)
    return data

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    evaluate()
