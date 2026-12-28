"""Independent GAP readback and arithmetic invariants for the auxiliary action."""
if not __debug__:
    raise RuntimeError("assertions required")

from ast import literal_eval
from collections import Counter
from copy import deepcopy
from itertools import product
from math import comb
from pathlib import Path
import json


def read_gap():
    lines=Path("audit_auxiliary.log").read_text(encoding="utf-8").splitlines()
    assert len(lines)==8 and lines[-1]=="auxiliary checks passed"
    out={}
    for i,key in enumerate(("groups","orbits","fibers","pair","trees","weights","ratios")):
        tag,s=lines[i].split(" ",1)
        assert tag==key.capitalize()
        data=literal_eval(s)
        if key not in ("trees","pair","ratios"):
            data=[[*x,n] for x,n in data]
        out[key]=sorted(data)
    return out


def secondary(d):
    assert len(d["groups"])==8 and sum(x[-1] for x in d["groups"])==58
    for c,n,k,m in d["groups"]:
        assert n%c==0 and n*m==60
        assert k>=5 and 60%(k*c)==0
        t=n//c
        while t%2==0:
            t//=2
        assert k==t*m
    # Recover the transfer histogram from the W-orbits and the six
    # quotient choices. Two of the six keep the order-two Sylow fixed.
    assert len(d["orbits"])==6 and sum(x[-1] for x in d["orbits"])==675
    hist=Counter()
    groups=Counter()
    for m,h,k,b,s,n in d["orbits"]:
        assert k*h==4 and s*m==54*h and s%b==0
        groups[m,h,s]+=n
        hist[1,k,b,k]+=n*16
        hist[2,k,b,b*k]+=n*8
    assert all(n%m==0 for (m,h,s),n in groups.items())
    assert [[*p,n] for p,n in sorted(hist.items())]==d["fibers"]
    assert sum(hist.values())==360*45
    assert d["pair"]==[[0,1+5*3,22],[1,comb(5,2),25]]
    # Read the three rows in ordinary cycle notation independently.
    rows=[["345","234","134"],["354","254","154"],["243","143","245","145"]]
    def images(cycle):
        v=list(map(int,cycle))
        return tuple(v[(v.index(i)+1)%3] if i in v else i for i in range(1,6))
    triples={(a,b,e) for a,b,e in product(range(3),range(3),range(2)) if a!=b}
    assert {tuple(t[:3]) for t in d["ratios"]}==triples and len(d["ratios"])==12
    for a,cycles in enumerate(rows):
        got={tuple(t[3:]) for t in d["ratios"] if t[0]==a}
        assert got=={images(c) for c in cycles}
    assert len({tuple(t[3:]) for t in d["ratios"]})==10
    flags=set()
    for k,*row in d["trees"]:
        assert k in (3,4) and len(row)==k+4
        bits=row[:k]
        flags.add(tuple(bits))
        order,n,cosets,total=row[k:]
        assert order in (1,2,4,8)
        assert n==(comb(5,2)*2*5 if k==3 else comb(comb(5,2),2)*8)
        assert cosets*(5 if len(set(bits))==1 else 1)==n
        assert total*order==cosets and total>=3
    assert len(d["trees"])==24
    assert flags==set(product(range(2),repeat=3)) | set(product(range(2),repeat=4))
    rows=[]
    for same,rank in product((0,1),(1,2)):
        count=(3 if same else 6)*8*(2 if rank==1 else 6)
        # The Sylow of order 16 is transitive on the 8 nonzero vectors.
        # Ordered bases have trivial stabilizer.
        size=(1+same)*(3-rank)
        rows.append([same,rank,size,1,size,count])
    assert d["weights"]==rows and sum(x[-1] for x in rows)==576


def audit(data,expected):
    secondary(data)
    assert json.dumps(expected,sort_keys=True)==json.dumps(data,sort_keys=True)


def main():
    target=read_gap()
    data=json.loads(Path("auxiliary.json").read_text(encoding="utf-8"))
    audit(data,target)
    n=0
    for key in target:
        for mode in range(4):
            d=deepcopy(data)
            if mode==0:
                d[key].pop(0)
            elif mode==1:
                d[key][-1][0]+=1
            elif mode==2:
                d[key][0][-1]+=1
            else:
                d[key].append(d[key][1])
            try:
                audit(d,target)
            except AssertionError:
                n+=1
            else:
                raise AssertionError("corruption accepted")
    print("Independent auxiliary tests",[(k,len(t)) for k,t in target.items()])
    print("16200 fibers, 24 trees and 576 weight tests. Rejected",n,"mutations.")


if __name__=="__main__":
    main()
