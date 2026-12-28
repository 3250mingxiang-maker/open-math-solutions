"""Detect which equality configurations the conditional price search must keep."""
from verify_rigidity import *
from brick import d6,fast54
from pathlib import Path
import json,sys
def equations(file):
    cert=json.loads(Path(file).read_text())
    S=dict(tuple(map(int,line.split())) for line in Path('core6750000_1.txt').read_text().splitlines())
    primary=set(S)
    S.update(cert['extra'])
    p={tuple(x[:4]):x[4]for x in cert['prices']}
    sym=list(map(fast54,d6(G)));J,M,Y=sym[3],sym[6],sym[9]
    def canon(w):return min(f(w)for f in sym)
    ref={canon(w)for w in book(G)}
    print('reference orbits',len(ref),'primary',len(ref&primary),'active',len(ref&S.keys()),'missing',ref-S.keys())
    if ref-S.keys():return
    def key(a,b,x,y):
        l=min((a,b,x,y),(Y(a),Y(b),Y(y),Y(x)))
        r=min((M(b),M(a),M(x),M(y)),(J(b),J(a),J(y),J(x)))
        return min(l,r),int(l<r)-int(l>r)
    root=remap(H,G);neighbors=[remap(H,translate(G,d)) for d in dirs[1:]]
    rows={}
    for w in book(H):
        v=root(w);adj=[f(w) for f in neighbors];c=Counter()
        e=S[canon(v)]-1381796
        t=cert['reserve']
        h=6*(t if e>=5368204 else e)
        for j in range(6):
            a=S[canon(adj[j])]-1381796
            if a>=5368204:h+=a-t
            k,z=key(*(sym[-j%6](u) for u in (v,adj[j],adj[j-1],adj[(j+1)%6])))
            if z:c[k]+=z
        I=tuple(sorted((k,z)for k,z in c.items()if z))
        assert rows.setdefault(I,h)==h
    print('compressed equations',len(rows),'variables',len({k for I in rows for k,z in I}))
    res=Counter(h+sum(z*p.get(k,0)for k,z in I)-2889624 for I,h in rows.items())
    print('slack range relative to target',min(res),max(res),'at or below',sum(v for k,v in res.items()if k<=0))
    return rows
if __name__=='__main__':equations(sys.argv[1]if len(sys.argv)>1 else 'round3_certificate.json')
