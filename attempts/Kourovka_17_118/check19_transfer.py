"""Supplemental finite checks behind the two group constructions.
No certificate generator is imported. Python standard library, exact integers.
"""
from itertools import product
from math import factorial, prod, comb
from collections import Counter
if not __debug__:raise SystemExit('Assertions required.')
F=range(7)
def power(t,a,b,c):return t*pow(a*b*c,6,7)%7
def line(t,a,b,c):
    z=0
    for bits in product((0,1),repeat=3):
        inputs=[u if keep else t for u,keep in zip((a,b,c),bits)]
        z+=(-1)**sum(bits)*power(t,*inputs)
    return z%7
def polar(v):
    # Repeatedly take h(x+d)-h(x), starting with x^6.
    h=[pow(x,6,7) for x in F]
    for d in v:
        h=[(h[(x+d)%7]-h[x])%7 for x in F]
    return h[0]
L={w:line(*w) for w in product(F,repeat=4)}
assert all(b==(w[0] if not any(w[1:]) else 0) for w,b in L.items())
assert len(L)==2401 and sum(bool(b) for b in L.values())==6
print('PASS eight pullbacks on 2401 points: support 6, line size 7, quotient',len(L)//7)
cnt=Counter()
for v in product(F,repeat=6):
    b=polar(v)
    assert b==factorial(6)*prod(v)%7
    cnt[b]+=1
assert sum(cnt.values())==117649 and cnt[0]==7**6-6**6
print('PASS six-variable polarization on all 117649 tuples. Output counts',sorted(cnt.items()))
d=[0]*19
for a in product(F,repeat=3):
    n=sum(a)
    left=factorial(n)//prod(factorial(x) for x in a)
    contexts=(19-n)*factorial(18-n)//prod(factorial(6-x) for x in a)
    d[n]+=min(left,contexts)
assert sum(d)==105221
e=2*sum(d)-1
# Fiber product over F_7^4 of eight copies pulled back from rank four.
# In each factor a fiber has size |X|/7^4. Remove another 7 powers of 7
# when quotienting the central 8-space by the kernel of its signed sum.
u=4+8*(e-4)-7
assert u==1683493
print('algebra dimension upper bounds by length',d)
print('PASS total <=',sum(d),'affine log7 order <=',e,'line group log7 order <=',u)
assert 7**19==11398895185373143 and 7**25==1341068619663964900807
assert factorial(24)//factorial(6)**4==2308743493056 and comb(9,5)==126
print('PASS characteristic lower bound',7**19,'next target',7**25)

