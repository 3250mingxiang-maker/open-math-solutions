"""Small linear-action counts and the remaining arithmetic for the extended bound.
Run 'python rank4.py 3' and 'python rank4.py 5' first.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from pathlib import Path
from bounds import F,Counter,odd_primes,factors,ordmod,v
import json

def free_loss(q,d,p):
    e=ordmod(q,p)
    m=d//e
    k=(q**e-1)//(p**v(q**e-1,p))
    assert m<2*p and k>=2
    return 1-(1-F(1,q**e))**m*(1-F(1,k**(p-1)) if m>=p else 1)

def main():
    for q,a,b,c in [(3,1718,298,16),(5,16952,2579,64)]:
        data=json.loads(Path('rank4_F%d.json'%q).read_text())
        assert (data['total'],data['classes'],data['minimum'])==(a,b,c)
        assert sum(data['raw'].values())==a
        assert sum(x['classes'] for x in data['by_order'].values())==b
        assert min(x['minimum'] for x in data['by_order'].values())==c
    assert 2*25+5+1<64 and 2*25+5+5+2<64
    # A selected 16-by-4 set over F3, with line intersections at most 2
    # inside each 4-element fiber. The 7-dimensional extension uses two slices.
    def cap6(k):
        return max(min(16,3**j)*2**(k-j)
                   for j in range(5) if 0<=k-j<=2)
    def cap7(k):
        if k==7:
            return 128
        return max(cap6(k),2*cap6(k-1)) if k else 1
    for d,cap in [(6,cap6),(7,cap7)]:
        loss=sum((d//ordmod(3,p))*cap(d-ordmod(3,p)) for p in odd_primes(3,d))
        print('F3 dimension',d,'flat bounds',[cap(i) for i in range(d+1)],'loss <=',loss)
        assert loss<2**d
    B=1728*7**4
    rows=[]
    for q in [3,5,7,11,13]:
        d={3:8,5:6}.get(q,4)
        while q**d*72<B:
            for h in range(72,(B-1)//q**d+1,8):
                if not any(p not in (2,q) and a>=2 for p,a in Counter(factors(h)).items()):
                    continue
                assert h<1728
                top=2**(v(h,2)-2)
                C=[p for p in odd_primes(q,d) if h%p==0]
                if top<=4:
                    low=F(q-1,q)**2
                    loss=sum(free_loss(q,d,p) for p in C)
                else:
                    assert (q,d)==(7,4)
                    if top==8:
                        low=F(24,49)
                        assert v(h,3)<=3
                        # An order-27 nonabelian 3-group projects faithfully onto
                        # the first triple and has at least 270 free triples.
                        assert F(73,343)<F(3,7)
                        loss=sum(F(3,7) if p==3 else free_loss(q,d,p) for p in C)
                    elif top==16:
                        low=F(24,49)*F(6,7)
                        assert v(h,3)<=2
                        loss=sum(F(2,7) if p==3 else free_loss(q,d,p) for p in C)
                    else:
                        assert (h,top,C)==(1152,32,[3])
                        low=F(6**3*4,7**4)
                        loss=F(2,7)
                assert low>loss,(q,d,h,low,loss)
                rows.append([q,d,h,top,C,str(low),str(loss)])
            d+=1
    assert 17**4*72>B and len(rows)==51
    print('limit',B,'triples',len(rows),'by dimension',sorted(Counter(tuple(t[:2]) for t in rows).items()))
    print('minimum margin',min(F(a)-F(b) for *_,a,b in rows))
    Path('extended_bounds.json').write_text(json.dumps(dict(limit_exclusive=B,
        fields=['r','d','h','max_2_intersection','active_odd','low','loss'],cases=rows),indent=2)+'\n')

if __name__=='__main__':
    main()
