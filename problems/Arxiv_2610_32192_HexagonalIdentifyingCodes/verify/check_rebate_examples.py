"""Independent physical checks of the discharging identities on example codes."""
from pathlib import Path
from fractions import Fraction as F
from check_mean import prices
from switches import base,other,geometric_witness
from explore import linearize
from faces import G,Q,D0,translated
from brick import fast54,d6,clauses
import json,sys,numpy as np
if not __debug__:raise SystemExit('enable assertions')
L=1381796
D=6750000-L
dirs=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
rot=list(map(fast54,d6(G)))
J,M,Y=rot[3],rot[6],rot[9]
def canon(w):return min(f(w)for f in rot)
def check(name):
    C=json.loads(Path(name).read_text());t=C['reserve']
    A=set(int(s.split()[0])for s in Path('core6750000_1.txt').read_text().splitlines())
    E={u for u,v in C['extra']};assert not A&E and len(A)==2993
    current={}
    for a,b,l,r,p in C['prices']:
        for key,val in [((a,b,l,r),p),((Y(a),Y(b),Y(r),Y(l)),p),
                        ((M(b),M(a),M(l),M(r)),-p),((J(b),J(a),J(r),J(l)),-p)]:
            assert current.setdefault(key,val)==val
    old,edge=prices()
    en=np.memmap('energy.bin',np.int32,mode='r')
    rr=clauses(G)
    total=active_n=paid=0;minimum=10**18
    def example(a,b,z,bits):
        nonlocal total,active_n,minimum,paid
        rho=geometric_witness(a,b,z,bits);n=len(bits)//2
        _,index,inv=linearize(a,b,z)
        W=[];V=[];R=[];N=[]
        for m in range(n):
            x,y,s=inv(2*m);assert s==0
            def on(i,j):
                h=(i+j)%2
                return bits[index(x+(j-i-h)//2,y+(j+i-h)//2,h)%len(bits)]=='1'
            B={u for u in G if on(*u)}
            w=sum(1<<i for i,u in enumerate(G)if u in B)
            assert all(w&row for row in rr)
            W.append(w);V.append(canon(w))
            charge=sum(int(en[sum(1<<k for k,u in enumerate(translated(Q,d))if u in B)])for d in D0)
            for r in rot[:6]:
                v=r(w);charge+=old.get(frozenset(q for i,q in enumerate(G)if q in edge and v>>i&1),0)
            R.append(charge-L);assert R[-1]>=0
            N.append([index(x+(j-i)//2,y+(j+i)//2,0)//2%n for i,j in dirs])
        assert F(sum(R),n)+L==917809200*(rho-F(18,43))
        active=[v in A or v in E for v in V]
        money=[6*r for r in R]
        for m,r in enumerate(R):
            if r<D:
                if V[m] not in A:assert any(R[u]>=D for u in N[m])
                continue
            for u in N[m]:money[u]+=r-t;money[m]-=r-t
        for m,r in enumerate(R):
            if active[m]:continue
            targets=[u for u in N[m] if r<D and V[u]in A]
            if not targets:targets=[u for u in N[m] if active[u]]
            if targets:
                pay=(money[m]-6*t)//len(targets);assert pay>=0
                for u in targets:money[m]-=pay;money[u]+=pay
        balance={}
        for m,r in enumerate(R):
            if not active[m]:continue
            active_n+=1
            for j,u in enumerate(N[m]):
                if not active[u]:continue
                q=[m,u,N[m][(j-1)%6],N[m][(j+1)%6]]
                key=tuple(rot[-j%6](W[v])if active[v]else 0 for v in q)
                p=current.get(key,0);money[m]+=p;paid+=int(p!=0)
                balance[m,j]=p
        assert all(N[N[m][j]][(j+3)%6]==m and balance[N[m][j],(j+3)%6]==-p for (m,j),p in balance.items())
        assert sum(money)==6*sum(R) and min(money)>=C['floor6']
        total+=n;minimum=min(minimum,min(money))
    paths=sorted(Path('cylinders').glob('*.json'))+sorted(Path('round2_cylinders').glob('*.json'))
    assert len(paths)==36
    for f in paths:
        q=json.loads(f.read_text());example(q['a'],q['b'],q['z'],q['bits'])
    for pattern in ['1','01','0010111','00110101010010001']:
        example(5,1,-2,''.join([base,other][int(b)] for b in pattern))
    print('PASS',len(paths)+4,'periodic examples',total,'faces',active_n,'active',paid,'nonzero signed receipts','minimum',minimum)
if __name__=='__main__':check(sys.argv[1]if len(sys.argv)>1 else 'round3_certificate.json')

