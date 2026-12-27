"""Exact split F4 torus, 3-rank, and normalizer estimates."""
from math import lcm,prod
from fractions import Fraction as F
from itertools import product
import numpy as np
import sympy as s
from small_profiles import factor,part

def weyl():
    I=s.ImmutableMatrix(s.eye(4))
    C=s.ImmutableMatrix([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]])
    R=[I-I[:,i]*C[i,:] for i in range(4)]
    W={I:()}
    work=[I]
    for u in work:
        for i,v in enumerate(R):
            a=u*v
            if a not in W:
                work.append(a)
                W[a]=W[u]+(i,)
    roots={w[:,j] for w in W for j in (0,3)}
    assert len(W)==1152 and len(roots)==48
    assert all(any(x%3 for x in b) for b in roots)
    u=R[0]*R[1]
    v=next(w for w in W if w*u==u*w and w**3==I and w not in [u,u**2,I])
    P={u**i*v**j for i in range(3) for j in range(3)}
    assert u**3==I and len(P)==9
    V=np.array(list(product(range(3),repeat=4)),dtype=np.int64)
    fixed=np.ones(len(V),dtype=bool)
    for a in P-{I}:
        f=np.all((V@np.array(a,dtype=np.int64)-V)%3==0,axis=1)
        assert f.sum()==9
        fixed &= f
    assert fixed.sum()==3
    print('W3 generators',W[u],W[v],'fixed vector counts: each nonidentity 9, common 3')
    x=s.symbols('x')
    todo={d:s.expand(s.cyclotomic_poly(d,x)**(4//int(s.totient(d)))) for d in (1,2,3,4,6,8,12)}
    orders={}
    for w in W:
        # Postpone all multiplications with the Weyl group until a match.
        poly=w.charpoly(x).as_expr()
        for d,m in list(todo.items()):
            if poly!=m:continue
            del todo[d]
            c=sum(v*w==w*v for v in W)
            orders[d]=c
            assert w**d==I
            M=sum((x**j*w**j for j in range(d)),s.zeros(4))
            den=1
            for beta in roots:
                pol=[s.Poly(i,x,domain=s.QQ) for i in [s.cyclotomic_poly(d,x),*list(M*beta)]]
                vals=[s.Poly(1,x,domain=s.QQ)]
                cur=pol[0]
                for f in pol[1:]:
                    if f.is_zero:
                        vals.append(s.Poly(0,x,domain=s.QQ))
                    else:
                        a,b,cur=s.gcdex(cur,f)
                        vals=[z*a for z in vals]+[b]
                assert sum((a*b for a,b in zip(vals,pol)),s.Poly(0,x,domain=s.QQ)).as_expr()==1
                for a in vals:
                    for t in a.all_coeffs():den=lcm(den,int(t.q))
            print('d',d,'word',W[w],'centralizer',c,'denominator',den)
            assert set(factor(den))<={2,3}
        if not todo:break
    assert not todo and orders=={1:1152,2:1152,3:72,4:96,6:72,8:8,12:12}
    assert all((F(1152,625)*F(4,3)**4<=6,F(72,49)*F(13,9)**2<=6,
                F(96,25)*F(10,9)**2<=6,F(128,81)*F(4,3)**4<=6))

def bounds():
    q=3
    B=F(3*(6*q**4)**2*(2*q**37+2*q**36+(100+q)*q**32),2*q**52)
    print('q >= 3 bound',B)
    assert B<1
    q=2
    sp=lambda m:2**(m*m)*prod(4**i-1 for i in range(1,m+1))
    g=2**24*prod(2**i-1 for i in (2,6,8,12))
    M=[2**15*sp(3),2**20*6*168,sp(4),6*2**12*15*3*15*63,
       3*2**12*(2**8+2**4+1)*63*3]*2+[2*168**2,2*216**2,35942400,4*6065280]
    assert all(g%m==0 for m in M)
    Y={3:128,5:96,7:72,13:12,17:8}
    assert set(factor(g))==set(Y)|{2}
    for r,y in sorted(Y.items()):
        z=F(y*y*sum(m for m in M if m%part(g,r)==0),g)
        print('q 2 prime',r,'Y <=',y,'bound',z)
        assert z<1

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    weyl()
    bounds()
