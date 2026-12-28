"""Classify zero-cost cycles and independently check the local switch family.
Run critical.py first to regenerate the tight graphs.
"""
from pathlib import Path
from fractions import Fraction as F
from verify_periods import N,check_brick,geometric_witness
from explore import linearize,check_cycle
from itertools import product
import json
if not __debug__:raise SystemExit('enable assertions')
base=json.loads(Path('cylinders/5_1.json').read_text())['bits']
assert len(base)==126 and base.count('1')==53 and int(base[::-1],2)==26973497722367974736872614604099959047
def phi(v):
    x,y=v
    return (-6*x-4*y+(x+y)%2)%126
def flip(w):
    assert w[102]=='0'and w[107]=='1'
    return ''.join(str(1-int(c)) if j in (102,107)else c for j,c in enumerate(w))
other=flip(base)
def classify(a,b):
    D={}
    for line in Path(f'critical_{a}_{b}.txt').read_text().splitlines():
        i,p,h,x,y=map(int,line.split())
        assert i not in D and p in [0,1]and h>=0 and max(x,y)>=0
        D[i]=(p,h,(x,y))
    br,=[i for i,(p,h,z)in D.items()if min(z)>=0]
    assert (len(D),br)=={(5,1):(146,3285),(8,3):(159,22305186)}[a,b]
    seen=set();walks=[]
    for first in (0,1):
        x=br;path=[];word=[]
        while True:
            assert x not in path
            p,h,z=D[x]
            c=first if not path else int(z[0]<0)
            path.append(x);word.append(str(c));seen.add((x,c))
            x=z[c]
            assert D[x][0]==1-p and h==D[x][1]+53-126*c
            if x==br:break
        w=''.join(word);walks.append(w)
        assert len(w)==126 and w.count('1')==53
        phase=D[br][0]
        aligned=w[-phase:]+w[:-phase] if phase else w
        check_cycle(list(map(int,aligned)),linearize(a,b)[0])
        assert geometric_witness(a,b,(b-a)//2,aligned)==F(53,126)
        # Map every bit of this return path into the reference brick-wall phase.
        def reference(i):
            return (i+102)%126 if (a,b)==(5,1) else (23*i-4*(i%2)+88)%126
        assert len({reference(i)for i in range(126)})==126
        expected=(base,other)[first if a==5 else 1-first]
        assert all(c==expected[reference(phase+j)]for j,c in enumerate(w))
    assert seen=={(i,c)for i,(_,_,z)in D.items()for c in (0,1)if z[c]>=0}
    diff=[i for i,(x,y)in enumerate(zip(*walks))if x!=y]
    assert diff==([0,5]if a==5 else [0,27])
    print((a,b),'states',len(D),'edges',len(seen),'branch',br,'phase',D[br][0],
          'two first returns of length 126, weight 53, offsets',diff)
def verify_switch():
    for w in [base,other]:
        assert geometric_witness(5,1,-2,w)==F(53,126)
    # Centers associated to distinct switches have parity-preserving differences.
    for x,y in product(range(-4,5),range(-5,6)):
        assert (x,y)==(0,0)or (x+y)%2 or (3*x+2*y)%63
    # Rows incident to either switched vertex are directly tested as well.
    a=next((x,y)for x,y in product(range(-12,13),repeat=2)if phi((x,y))==102)
    b=(a[0],a[1]-1)
    assert phi(b)==107 and base[102]=='0'and base[107]=='1'
    def selected(v):return (base[phi(v)]=='1')^(v in (a,b))
    # An affected trace has its center within one step of a switched point.
    for x in N(a)|N(b):check_brick(x,selected)
    print('switched phases 102,107, both uniform codes and one isolated flip checked')
    # The reflection in axial coordinates is an involutive graph automorphism.
    def R(x,y,s):return (x,-x-y-s,s)
    from explore import closed
    for x,y,s in product(range(-4,5),range(-4,5),range(2)):
        assert R(*R(x,y,s))==(x,y,s)
        assert {R(*u)for u in closed((x,y,s))}==closed(R(x,y,s))
        t=2*(3*x-8*y)-5*s
        u,v,q=R(x,y,s)
        assert (2*(u-5*v)-3*q-23*t+4*s)%126==0
    # A switch goes from an even point (x,y,0) to (x-1,y-1,1).
    # After the involution the difference is (-1,1,1) from even to odd.
    assert 2*(-1+5)-3==5 and 2*(-3-8)-5==-27
if __name__=='__main__':
    verify_switch()
    classify(5,1);classify(8,3)

