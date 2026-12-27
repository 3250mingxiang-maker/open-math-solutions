"""Low-dimensional B, C and D estimates. The input classifications are in low_rank.md."""
from fractions import Fraction as F
from pathlib import Path
import json
from math import prod
from itertools import combinations_with_replacement
from rank_bounds import profiles, lines, moving
from small_profiles import I, factor


def small_fields():
    # Check coverage by recomputing the orders and replaying only the needed records.
    from explore import replay
    specs = {('S',4,q) for q in range(3,17) if len(factor(q))==1}
    specs.update(('S',6,q) for q in (2,3,4,5))
    specs.update(('B',7,q) for q in (3,5))
    specs.update((h,8,q) for h in ('D+','D-') for q in (2,3,4))
    count=pairs=0
    for item in map(json.loads,Path('grid.jsonl').read_text().splitlines()):
        model=tuple(item['spec'])
        if model not in specs:continue
        h,n,q=model
        group=I(n,h[-1],q)
        if h=='S':
            group//=1+(q%2)
        elif h=='B':
            group//=4
        else:
            group//=2 if q%2==0 else (4 if h=='D-' else 8)
        assert item['order']==group and not item['unresolved'] and item['scope']=='all'
        assert [tuple(rec['primes']) for rec in item['certified']]==list(
            combinations_with_replacement(sorted(factor(group)),2))
        pairs+=replay(item)
        specs.remove(model)
        count+=1
    assert not specs
    print('Existing low-dimensional grid replay:',count,'models,',pairs,'pairs')


def sp4():
    q=17
    geom=F(32,q**3)+F(768,q**4)
    rest=F((q+1)**4*(9*q**5+6*q**4+q**3+20000),q**4*(q**2-1)*(q**4-1))
    assert geom+rest < F(3,4)
    print('Sp4 from q = 17:',geom+rest,'< 3/4')


def bc3():
    q=7
    # Shift to x=q-7. Positive slack coefficients prove the full half-line.
    from sympy import Poly, Symbol
    x=Symbol('x')
    Q=x+7
    glgu=sum(2*Q**3*(Q-t)*(Q**2-1)*(Q**3-t) for t in (-1,1))
    group_sum=6*(Q**3-Q)**3+glgu+3*Q**3*(Q**6-1)+2*Q**6+Q**3
    assert all(c>0 for c in Poly(13*Q**9-group_sum,x).all_coeffs())
    a=F((q+1)**2,q**5)+F(144,q**7)+F(64,q**6)+F(36,q**8)+F(2*q**4,q**6-q**3)
    a+=F(4*(q*q+q+1)**2,q**6)+F(4*(q*q+q+1)**2,q**10)+F(36,q**12)
    z=F(6*(q**3+1),7)**2*(2*q**14)
    z+=9*q**6*(4*q**11+13*q**9)+q**10*(4*q**8+10**7)
    b=z*F(20,9*q**21)
    assert prod(1-F(1,q**(2*i)) for i in (1,2,3))>F(9,10)
    assert F(48,27)*(1+F(1,q))**3 < 3 and F(4,5)*(1+F(1,q**2)) < 1
    assert a+b<F(7,10)
    print('Sp6 and odd Omega7 from q = 7:',a+b,'< 7/10')


def d4():
    q=5
    assert prod(1-F(1,q**i) for i in (2,4,4,6))>F(9,10)
    assert F(192,243)*(1+F(1,q))**4 < F(21,10)
    assert F(32,25)*(1+F(1,q**2))**2 < F(21,10)
    assert F(12,7)*(1+F(1,q))*(1+F(1,q**3)) < F(21,10)
    assert 16*(120*1050000000+6*182*3628800) < 210*10**10
    assert 128*1451520<2*10**8
    assert 8*(9*9+3*5+9*6)==1200
    ps=list(profiles(8,'+'))
    a=3*(lines(8,'+',q,ps)+moving(8,'+',q,ps))
    m=16*q**15+80*q**14+128*q**13+1200*q**12+128*q**11+208*q**9+211*10**10
    b=F(21,10)**2*F(m*20,9*q**20)
    assert a+b==F(3381803234986973,3941802978515625)<F(9,10)
    print('D4 plus from q = 5:',a+b,'< 9/10')
    ps=list(profiles(8,'-'))
    # Use the general estimate with two explicit improvements in minus type.
    # The q=5 row's singular line term has A=2q^3, B=C=6.
    # The d=4 singular term is impossible. Its general estimate has B=80.
    assert ps==[(1,-1,3,2),(1,1,3,2),(2,-1,1,4),(3,-1,1,2),(3,1,1,2),(4,-1,1,0)]
    old=F(4*(12*2*q**3+36),q**6)+F(4*80**2,q**6)
    new=F(4*(12*(q+1)**2+36),q**6)
    a=lines(8,'-',q,ps)+moving(8,'-',q,ps)-old+new
    # Independent entry-by-entry sum of the remaining terms at q=5.
    assert a==lines(8,'-',q,ps)+new+F(4*72**2,q**9)+F(4*128**2,q**9)+F(32*(6*1250+9),q**12)+F(32*30**2,q**15)+F(32*(2+36),q**16)
    assert F(48*2,27)*(1+F(1,q))**4 < 8
    assert 4*(1+F(1,q**2)) < 5 and F(10,1-F(1,q**4))<11
    b=F((q**16*(2*q**10+8*q**8)+121*q**8*2*q**12)*20,9*q**28)
    assert a+b<F(4,5)
    print('D4 minus from q = 5:',a+b,'< 4/5')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    sp4()
    bc3()
    d4()
    small_fields()
