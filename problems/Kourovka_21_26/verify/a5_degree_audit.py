"""Compare the coset computations with GAP and independent tree counts."""
if not __debug__:
    raise RuntimeError("assertions required")

from ast import literal_eval
from collections import Counter
from copy import deepcopy
from itertools import combinations_with_replacement
from pathlib import Path
import json


def reread():
    lines=Path("audit_degree.log").read_text(encoding="utf-8").splitlines()
    assert len(lines)==13 and lines[-1]=="degree checks passed"
    def get(line,tag):
        assert line.startswith(tag+" ")
        return literal_eval(line[len(tag)+1:])
    pairs=[[*p,n] for p,n in get(lines[0],"Pairs")]
    details=[[*p,n] for p,n in get(lines[1],"Full")]
    assert sum(p[-1] for p in pairs)==sum(p[-1] for p in details)==576
    summary=Counter()
    for size,aa,ab,ac,au,bb,bc,bu,cc,cu,uu,n in details:
        assert max(aa,ab)<=min(ac,au,bc,bu,cc,cu,uu)
        assert ac<=min(au,bu,cc,cu,uu)
        summary[size,aa,ab,bb,min(ac,au,bc,bu,cc,cu,uu)]+=n
    assert [[*x,y] for x,y in sorted(summary.items())]==pairs
    symbols={1:"A",2:"B",4:"C",8:"U"}
    four=[]
    for (nums,q),n in get(lines[2],"Four"):
        assert len(nums)==4 and q>0 and 1024%q==0
        four.append(["".join(symbols[i] for i in nums),1024//q,n])
    four.sort()
    assert sum(n for _,_,n in four)==252
    assert sum(1024//k*n for _,k,n in four)==15**4
    assert [u for u in four if u[1]==1]==[["AAAB",1,2],["AAAC",1,2]]
    joins=[]
    for i,letters in enumerate(["AB","ABC","ABCU"]):
        sizes=[r for w,r,n in four if set(w)<=set(letters) for _ in range(n)]
        assert sum(1024//r for r in sizes)==[12,14,15][i]**4
        assert min(sizes)==1
        n=len(sizes)
        k=sizes.count(1)
        for j in range(3):
            m=4*2**j
            assert get(lines[3+3*i+j],"Counts")==[2<<i,m,k,n]
            if k>0:
                joins.append([letters,m,1,k,n])
            else:
                assert letters=="AB" and m==16
                # Expand the actual 76 orbit indices to degree eight.
                t=[sizes[a]*sizes[b]*(1+(a==b))
                   for a,b in combinations_with_replacement(range(len(sizes)),2)]
                assert t.count(1)==1 and t.count(2)==42
                # At 16 either repeat the unique free type or pair it
                # with any order-two stabilizer. These are all the ways.
                joins.append([letters,m,2,1+t.count(2),n])
            n=n*(n+1)//2
            k=k*(k-1)//2
    return dict(pairs=pairs,details=details,four=four,joins=joins)


def check(data,expected):
    assert json.dumps(data,sort_keys=True)==json.dumps(expected,sort_keys=True)


def main():
    data=json.loads(Path("a5_degree.json").read_text(encoding="utf-8"))
    expected=reread()
    check(data,expected)
    count=0
    for key in expected:
        for i in range(3):
            test=deepcopy(data)
            if i==0:
                test[key].pop()
            elif i==1:
                test[key][0][-1]+=1
            else:
                test[key][len(test[key])//2][-2]+=1
            try:
                check(test,expected)
            except AssertionError:
                count+=1
            else:
                raise AssertionError("corrupt table accepted")
    print("Degree comparisons",[(k,len(rows)) for k,rows in expected.items()])
    print("Independent order comparison passed. Rejected",count,"mutations.")


if __name__=="__main__":
    main()
