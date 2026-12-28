"""Direct brick-wall and integer checks, standard library only.
For the large lower bounds regenerate the automata with sweep.py. Here we
reconstruct the 5,1 case in pure Python and check every upper witness in the
physical brick wall. Do not use -O.
"""
import sys
if not __debug__:raise SystemExit('rerun without -O')
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations
from math import gcd
import json

def N(p):
    i,j=p
    return {p,(i-1,j),(i+1,j),(i,j+1-2*((i+j)%2))}

def check_brick(v,selected):
    def trace(u):return {w for w in N(u) if selected(w)}
    t=trace(v)
    assert t
    others=set.union(*(N(x) for x in N(v)))-{v}
    assert len(others)==9
    for u in others:assert t!=trace(u),(u,v,t)

def geometric_witness(a,b,z,bits):
    g=gcd(a,b);p=a//g;q=b//g
    c=pow(q,-1,p) if p>1 else 0;d=(q*c-1)//p
    assert q*c-d*p==1 and len(bits)%(2*g)==0
    def index(v):
        i,j=v;s=(i+j)%2;x=(j-i-s)//2;y=(j+i-s)//2
        return 2*(g*(q*x-p*y)+(c*y-d*x)%g)+(2*z+1)*s
    def selected(v):return bits[index(v)%len(bits)]=='1'
    for n in range(len(bits)):
        s=n%2;k,t=divmod((n-s*(2*z+1))//2,g)
        x=c*k+p*t;y=d*k+q*t
        v=(y-x,x+y+s)
        assert index(v)==n
        check_brick(v,selected)
        if (a,b)==(5,1):
            assert index(v)==-6*v[0]-4*v[1]+(v[0]+v[1])%2
    return F(bits.count('1'),len(bits))

def check_51(bits):
    # Rebuild the entire residual graph using the elementary Python path.
    from explore import linearize,graph
    bands=linearize(5,1)[0]
    A=graph(bands)
    assert len(A)==35310
    h=[0]*len(A)
    for k in range(1000):
        q=[max(t,h[y]-73,0 if x<0 else h[x]+53) for t,(x,y)in zip(h,A)]
        if q==h:break
        h=q
    else:raise AssertionError('no exact certificate')
    assert all((x<0 or h[i]>=53+h[x]) and h[i]>=h[y]-73 for i,(x,y)in enumerate(A))
    assert F(bits.count('1'),len(bits))==F(53,126) and len(bits)==126
    mask=int(bits[::-1],2)
    assert mask==26973497722367974736872614604099959047
    print('5,1 independently regenerated',len(A),'states,',sum(1+(x>=0)for x,y in A),
          'arcs,',k,'iterations, potential range',min(h),max(h))
    print('Lean witness mask',mask,'weight',mask.bit_count())

def main():
    directions=set();n=0
    files=list(Path('cylinders').glob('*.json'))
    for path in files:
        t=json.loads(path.read_text())
        a,b=t['a'],t['b']
        assert 0<=b<=a and t['z']==(b-a)//2
        assert set(t['bits'])=={'0','1'}
        assert geometric_witness(a,b,t['z'],t['bits'])==F(t['density'])>=F(53,126)
        assert t['history'][-1][2]=='certified'
        n+=len(t['bits'])
        for x,y,_ in permutations((a,b,-a-b)):
            directions.add((x,y));directions.add((-x,-y))
        if (a,b)==(5,1):check_51(t['bits'])
    assert len(files)>=32
    print('direct brick checks',len(files),'cylinders,',n,'representatives,',9*n,'comparisons')
    total=0;unresolved=[]
    for det in range(1,82):
        for a in range(1,det+1):
            if det%a:continue
            m=det//a
            for r in range(a):
                if not any(y%m==0 and (x-r*(y//m))%a==0 for x,y in directions):
                    unresolved.append((det,a,r,m))
                elif det<=80:total+=1
    print('HNF coverage using the certified directions',total,'lattices up to index 80, gaps through 81',unresolved)
    assert total==5314 and unresolved==[(81,9,0,9)]
    # For a putative improvement at index n there are exactly 2*n vertex
    # classes. The local lower certificate already gives rho > 21/50.
    local=json.loads(Path('lower_certificate.json').read_text())
    lower=F(18,43)+F(local['floor'],917809200)
    assert lower>F(21,50)
    remaining=[];count=0
    for det in range(1,108):
        k=(2*det*53-1)//126
        for a in range(1,det+1):
            if det%a:continue
            m=det//a
            for r in range(a):
                if det<107:count+=1
                if F(k,2*det)<lower:continue
                if not any(y%m==0 and (x-r*(y//m))%a==0 for x,y in directions):
                    remaining.append((det,a,r,m,k))
    assert count==9285 and len(remaining)==18 and all(n==107 and k==90 for n,a,r,m,k in remaining)
    print('after integrality and lower bound:',count,'lattices through index 106 excluded')
    print('remaining index 107 HNFs (107,r,1), candidate weight 90, r =',[r for n,a,r,m,k in remaining])
if __name__=='__main__':main()
