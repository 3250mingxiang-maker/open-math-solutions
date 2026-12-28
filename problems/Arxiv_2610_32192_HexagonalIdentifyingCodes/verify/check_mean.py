"""Independent sanity checks of the mean identities on all 32 stored codes.
Exact arithmetic. These examples are not needed to infer the universal bound.
"""
from fractions import Fraction as F
from pathlib import Path
import json,hashlib,mmap,struct
from math import gcd
from faces import G,Q,D0,translated
from brick import rotate,clauses
if not __debug__:raise SystemExit('enable assertions')

def prices():
    E=[p for p in G if (p[0]-2,p[1]) in G]
    H={}
    for k,a in json.loads(Path('lower_certificate.json').read_text())['prices']:
        v=[p for j,p in enumerate(E)if (k>>j)&1]
        for flip in [False,True]:
            for mirror in [False,True]:
                u=frozenset((4-x if flip else x,1-y if mirror else y) for x,y in v)
                b=-a if flip else a
                assert H.setdefault(u,b)==b
    return H,set(E)
def main():
    H,E=prices()
    rows=clauses(G)
    done=0;tested=0
    with open('energy.bin','rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as energy:
        assert hashlib.sha256(energy).hexdigest()=='deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d'
        for path in sorted(Path('cylinders').glob('*.json')):
            rec=json.loads(path.read_text());bits=rec['bits'];a,b,z=rec['a'],rec['b'],rec['z']
            g=gcd(a,b);p,q=a//g,b//g
            c=pow(q,-1,p)if p>1 else 0;d=(q*c-1)//p
            def black(i,j):
                s=(i+j)%2;x=(j-i-s)//2;y=(j+i-s)//2
                return bits[(2*(g*(q*x-p*y)+(c*y-d*x)%g)+(2*z+1)*s)%len(bits)]=='1'
            total=0;balance=0;high=0;n=len(bits)//2
            for m in range(n):
                k,t=divmod(m,g);x=c*k+p*t;y=d*k+q*t
                W={(i,j) for i,j in G if black(i+y-x,j+x+y)}
                w=sum(1<<i for i,u in enumerate(G) if u in W)
                assert all(w&r for r in rows)
                raw=0
                for off in D0:
                    h=sum(1<<i for i,v in enumerate(translated(Q,off))if v in W)
                    raw+=struct.unpack_from('<i',energy,4*h)[0]
                corr=0
                for _ in range(6):
                    corr+=H.get(frozenset(W&E),0)
                    W=set(map(rotate,W))
                assert raw+corr>=1381796
                total+=raw;balance+=corr;high+=raw+corr>=6750000
            assert balance==0 and F(total,n)==917809200*(F(bits.count('1'),len(bits))-F(18,43))
            assert high*331>=2*n
            done+=1;tested+=n
    print('exact mean and zero correction:',done,'periodic codes,',tested,'face representatives')
    assert done==32 and tested==2741
if __name__=='__main__':main()
