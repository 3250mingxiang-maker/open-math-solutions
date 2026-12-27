"""Uniform torus certificates for 2F4(q) and maximal class bounds including Tits."""
import sympy as s
from math import lcm
from fractions import Fraction as F
from small_profiles import factor,part

def torus():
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
    tau=I[:,[3,2,1,0]]*s.diag(2,2,1,1)
    assert tau**2==2*I and all(tau*R[i]==R[3-i]*tau for i in range(4))
    x=s.symbols('x')
    q=2*x**2
    todo=[(q-1,2),(q+1,2),(q-2*x+1,2),(q+2*x+1,2),(q**2-q+1,1),
          (q**2+q+1-2*x*(q+1),1),(q**2+q+1+2*x*(q+1),1)]
    assert s.expand(s.prod(u**a for u,a in todo)-(q**6+1)*(q**4-1)*(q**3+1)*(q-1))==0
    z=s.symbols('z')
    chars={s.expand(z**4*(u**a).subs(x,1/z)):(u,a) for u,a in todo}
    for w in W:
        if not chars:break
        A=w*tau
        ch=A.charpoly(z).as_expr()
        if ch not in chars:continue
        u,a=chars.pop(ch)
        c=sum(A*v==v*A for v in W)
        assert c<=96 and s.expand((I-x*A).det()-u**a)==0
        h=next(i for i in range(2,50,2) if A**i==2**(i//2)*I)
        # Iterate powers reduced modulo u so the Bezout witnesses stay small.
        m=s.Poly(u,x,domain=s.QQ)
        V=sum((s.rem(x**i,u,x,domain=s.QQ)*A**i for i in range(h)),s.zeros(4))
        den=1
        for beta in roots:
            pol=[m]+[s.Poly(i,x,domain=s.QQ) for i in V*beta]
            vals=[s.Poly(1,x,domain=s.QQ)]
            cur=m
            for f in pol[1:]:
                if f.is_zero:
                    vals.append(s.Poly(0,x,domain=s.QQ))
                else:
                    a1,b1,cur=s.gcdex(cur,f)
                    vals=[v*a1 for v in vals]+[b1]
            assert sum((a1*b1 for a1,b1 in zip(vals,pol)),s.Poly(0,x,domain=s.QQ)).as_expr()==1
            for v in vals:
                for t in v.all_coeffs():den=lcm(den,int(t.q))
        print('factor',s.expand(u),'power',a,'word',W[w],'h',h,'centralizer',c,'denominator',den)
        assert set(factor(den))<={2,3}
    assert not chars

def orders():
    q=8
    assert 96*F(13,8)**2/25<=11
    assert 12*F(2,5)<=11
    assert 16*F(9,8)**2/9<=11
    # Sum of class orders, allowing subfields, and the extra three PGL2(13)'s.
    high=2*q**16+q**15+8*q**8+4*q**10+2*q**10+2*q**10+1000*q**2+3*2184
    low=q**26*(1-F(1,q))*(1-F(1,q**4))
    val=F((11*q*q)**2*high,low)
    assert val<F(1,100)
    print('q >= 8 bound:',val,'< 1/100')
    g=17971200
    assert factor(g)=={2:11,3:3,5:2,13:1}
    # Rows are (order, local normalizer quotients for relevant full Sylows).
    M=[(11232,{3:8,13:6})]*2+[(10240,{}),(7800,{5:12,13:2}),(6144,{})]+[(1440,{})]*2+[(1200,{5:48})]
    for r in (3,5,13):
        ratios=[]
        for m,ys in M:
            assert g%m==0 and ((r in ys)==(m%part(g,r)==0))
            if r in ys:ratios.append((m,ys[r]))
        y=max(b for _,b in ratios)
        val=sum(F(m*y*y,g*b*b) for m,b in ratios)
        print('Tits: r',r,'Y',y,'bound',val)
        assert val<1

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    torus()
    orders()
