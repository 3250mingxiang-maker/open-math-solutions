"""Explicit path certificates. Positions are numbered by the path and by
the vertex along it (0..length). Only multiplier positions carry states.
The check does not call the path search or solve the group word problem.
"""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
from audit_five import parse
from collections import Counter
import json
# The second column is F for the free group on V0/V2, V1/V2.
# An integer h means positive monoid on Vi/Vh for the other two i.
PROOFS="""
22  2 0 1 2
26  2 0 1 20202
28  2 0 1 21212
46  F 0120101210 1212 2121
47  F 01010 101 2
48  F 010 10102 201
49  F 01010 1 212
55  F 01010 101 2
56  F 010 101 21012
59  F 02010 12021 202
60  F 01010 10101 2
61  F 01012 10101 210
67  0 02 1201 20
71  F 020 10202 201
72  F 020 12102 20121
74  F 02102120 12102121 20102102
75  F 02120 121 2
78  F 021 120 212
80  1 0210 12 21
82  F 010210210 10201021201 21201021202
83  F 020 121 2
84  F 020 1 202
85  F 02120 12021 212
86  F 021 120 212
87  1 0210 12 21
88  F 020 1 2
94  F 020 12021 202
96  F 020 12021 202
97  F 0 120210201201201 20102012012
98  F 010 102 20101
99  F 021020120 12012012101 20102012012
104 F 020 1 202
105 F 0 1 202
"""
def prune(es,h,W):
    I=range(3)
    n=list(map(len,W))
    assert all(m%2==n[0]%2 for m in n)
    assert {w[0] for w in W}=={w[-1] for w in W}==set(I)
    assert all(s in I and s!=t for w in W for s,t in zip(w,w[1:]))
    assert h in (0,1,2,None)
    sites=[(i,k) for i in I for k in range(n[i]) if (n[i]-k)%2==1]
    alive={(i,k,j) for i,k in sites for j in range(len(es))}
    fibers=[dict(e) for e in es]
    def passes(i,k,j,step):
        # Cross a row vertex, except that at an odd path's source
        # we change path color while retaining the same multiplier.
        if not k and step<0:
            return any((u,0,j) in alive for u in I if i!=u)
        r=k+step
        a=W[i][min(r,k)]
        if a not in fibers[j]:return True
        d=fibers[j][a]
        if r==0:
            nxt=[(u,1,W[u][0]) for u in I if u!=i]
        elif r==n[i]:
            nxt=[(u,n[u]-1,W[u][-1]) for u in I if u!=i and (h is None or h in (i,u))]
        else:
            nxt=[(i,r+step,W[i][min(r,r+step)])]
        return any((u,l,e) in alive and (b,d) in es[e] for u,l,b in nxt for e in range(len(es)))
    ranks=[]
    while alive:
        new={v for v in alive if passes(*v,1) and passes(*v,-1)}
        assert len(new)<len(alive), (h,W,new)
        ranks.append(len(alive)-len(new))
        alive=new
    return ranks

def audit():
    rows=json.loads(Path(__file__).with_name('five-grids.json').read_bytes())
    remaining={i for i,q in enumerate(rows) if q[1] in ('forest','cycle')}
    counts=Counter()
    for line in PROOFS.strip().splitlines():
        k,t,*w=line.split();k=int(k)
        remaining.remove(k)
        assert len(w)==3
        h=None if t=='F' else int(t)
        W=[tuple(map(int,s)) for s in w]
        r=prune(parse(rows[k][0]),h,W)
        counts['free group' if h is None else 'monoid']+=1
        print('PASS',k,t,*w,'removed per step',*r)
    assert counts=={'free group':27,'monoid':6} and remaining=={29,30,53,57,73,91}
    try:prune(parse(rows[22][0]),None,[(0,),(1,),(2,)])
    except AssertionError:pass
    else:raise RuntimeError('incorrectly certified unrestricted turns')
    print('PASS',dict(counts),'remaining',*sorted(remaining),'and failure control')
if __name__=='__main__':audit()
