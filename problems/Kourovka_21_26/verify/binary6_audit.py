"""Cross-check the binary six-space calculations using GAP's group action."""
if not __debug__:
    raise RuntimeError("assertions required")

from ast import literal_eval
from copy import deepcopy
from math import prod
from pathlib import Path
import json


def gap_result():
    lines=Path("audit_binary6.log").read_text(encoding="utf-8").splitlines()
    assert len(lines)==6 and lines[-1]=="binary six checks passed"
    records={}
    for line in lines[:-1]:
        key,raw=line.split(" ",1)
        assert key not in records
        records[key]=literal_eval(raw)
    assert set(records)=={"Linear","Orbits","Orders","Nines","Free"}
    return records


def check(d,g):
    assert d==g
    gl,w,n,k=d["Linear"]
    assert gl==prod(2**j * (2**(6-j)-1) for j in range(6))
    assert gl%w==0 and (gl//w)%3 and w==3**4
    assert n==4*w and k==1
    by_size={}
    for (size,a,b,c,e),m in d["Orbits"]:
        assert a+b*3+c*9+e*27==64 and a>=1 and m>0
        assert 3**max(j for j,x in enumerate((a,b,c,e)) if x)==(size if size<w else 27)
        by_size[size]=by_size.get(size,0)+m
    assert by_size=={1:1,3:22,9:22,27:4,81:1}
    assert sum(y for (o,_),y in d["Orders"] if o==3)==2*by_size[3]
    assert sum(z for (o,_),z in d["Orders"] if o==9)==2*3*6
    assert sum((x+1)*c for (_,x),c in d["Orders"])==w*4
    assert sum(row[0] for row in d["Nines"])==36
    assert all(a==9 and c==2**6-1 and t==9 for a,c,t in d["Nines"])
    assert d["Free"]==[n//w,36,9]
    assert [i for i in range(1,7) if (2**i-1)%9==0]==[6]
    assert gl%13 and gl%313
    assert 255*5**4+2*5**7==315625 and 5**8-315625==75000


def main():
    data=json.loads(Path("binary6.json").read_text(encoding="utf-8"))
    gap=gap_result()
    check(data,gap)
    tests=0
    for key in data:
        for mutate in ("remove","increase","truncate"):
            bad=deepcopy(data)
            if mutate=="remove":
                del bad[key]
            elif mutate=="increase":
                t=bad[key]
                while isinstance(t[0],list):
                    t=t[0]
                t[0]+=1
            else:
                bad[key].pop()
            try:
                check(bad,gap)
            except AssertionError:
                tests+=1
            else:
                raise AssertionError((key,mutate))
    assert tests==15
    print("All 50 subgroups, 81 element profiles, normalizer and order-nine classes agree.")
    print("Rejected",tests,"mutations. Integer lower bound in (172) is",5**8-315625)


if __name__=="__main__":
    main()
