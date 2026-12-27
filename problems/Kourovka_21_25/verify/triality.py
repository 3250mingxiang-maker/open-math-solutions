"""Weyl and order certificate for the triality groups in triality.md."""
from fractions import Fraction as F
from math import lcm
import sympy as s
from small_profiles import factor,part

def weyl():
    # D4 simple roots, central vertex 1 (numbering starts at 0).
    I=s.ImmutableMatrix(s.eye(4))
    C=s.ImmutableMatrix([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
    R=[I-I[:,i]*C[i,:] for i in range(4)]
    W={I:()}
    work=[I]
    for u in work:
        for i,v in enumerate(R):
            a=u*v
            if a not in W:
                work.append(a)
                W[a]=W[u]+(i,)
    roots={w[:,0] for w in W}
    assert len(W)==192 and len(roots)==24
    tau=I[:,[2,1,3,0]]
    assert tau**3==I and tau.T*C*tau==C
    x=s.symbols('x')
    poly=lambda d:s.cyclotomic_poly(d,x)
    todo={1:poly(1)* (x**3-1),2:poly(2)*(x**3+1),
          3:poly(3)**2,6:poly(6)**2,12:poly(12)}
    found=set()
    for w in W:
        A=w*tau
        ch=A.charpoly(x).as_expr()
        for d,m in todo.items():
            if d in found or s.expand(m)!=ch:continue
            found.add(d)
            size=sum(A*u==u*A for u in W)
            assert size=={1:12,2:12,3:24,6:24,12:4}[d]
            h=next(j for j in range(1,25) if A**j==I)
            assert h%d==0
            V=sum((x**j*A**j for j in range(h)),s.zeros(4))
            den=1
            for a in roots:
                # Obtain an explicit rational Bezout identity for the entries
                # of V a together with Phi_d. No prime >=5 divides a denominator.
                polys=[s.Poly(u,x,domain=s.QQ) for u in [poly(d),*list(V*a)]]
                vals=[s.Poly(1,x,domain=s.QQ)]
                cur=polys[0]
                for u in polys[1:]:
                    if u.is_zero:
                        vals.append(s.Poly(0,x,domain=s.QQ))
                    else:
                        v1,v2,cur=s.gcdex(cur,u)
                        vals=[z*v1 for z in vals]+[v2]
                assert sum((b*c for b,c in zip(vals,polys)),s.Poly(0,x,domain=s.QQ)).as_expr()==1
                for u in vals:
                    for t in u.all_coeffs():
                        den=lcm(den,int(t.q))
            assert set(factor(den))<={2,3}
            print('d =',d,'word',W[w],'h =',h,'centralizer',size,'roots',len(roots),'common denominator',den)
    assert found==set(todo)

from pathlib import Path
import re

def degrees():
    q=s.Symbol('q')
    Phi={i:s.cyclotomic_poly(i,q) for i in [1,2,3,6,12]}
    for parity in (0,1):
        rows=Path(__file__).with_name('data').joinpath(f'tri{parity}.txt').read_text().splitlines()
        assert rows[0].startswith('DegreesAndMultiplicities3D4ad_') and rows[-1]=='];'
        total=0
        st=0
        js=set()
        for row in rows[1:-1]:
            deg,mul=re.fullmatch(r'\[([^,]+), (.+)\],?',row).groups()
            assert re.fullmatch(r'[0-9q()+*/^ -]+',mul)
            m=s.sympify(mul.replace('^','**'),locals={'q':q})
            d=s.Integer(1)
            j=0
            if deg.startswith('1/2*'):
                d/=2
                deg=deg[4:]
            for t in deg.split('*'):
                base,_,ex=t.partition('^')
                a=int(ex) if ex else 1
                assert a>=1
                if base=='1':continue
                if base=='q':
                    j+=a
                    d*=q**a
                else:
                    assert base.startswith('Phi')
                    d*=Phi[int(base[3:])]**a
            js.add(j)
            if j>7:
                assert d==q**12 and m==1
                st+=1
            total+=m*d*d
        assert st==1 and s.expand(total-q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1))==0
        print('parity',parity,'rows',len(rows)-2,'exponents',sorted(js),'degree square sum and unique Steinberg row OK')
    for m,Q in ((9,1),(9,4),(9,7),(5,1)):
        assert pow(Q,3,m)==1
        assert all(sum(Q**i for i in range(3) if k>>i&1)%m for k in range(1,8))
    print('outer-node subset sums OK')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    weyl()
    degrees()
