"""Check the block certificates against independent GAP and tuple enumerations."""
if not __debug__:
    raise RuntimeError("assertions required")

from ast import literal_eval
from copy import deepcopy
from itertools import product
import json
from pathlib import Path


def check_gaps():
    raw=Path("audit_blocks.log").read_text(encoding="utf-8").splitlines()
    assert len(raw)==5 and raw[-1]=="block checks passed"
    def rows(i,key):
        assert raw[i].startswith(key+" ")
        return literal_eval(raw[i][len(key)+1:])
    scores=rows(0,"Scores")
    assert sum(n for f,n in scores)==576 and all(len(f)==10 and n>0 for f,n in scores)
    codes=["AA","AB","AC","AU","BB","BC","BU","CC","CU","UU"]
    pair=[]
    for i,key in enumerate(codes):
        take=set(codes)
        for vec,n in scores:
            take.difference_update(codes[j] for j,cost in enumerate(vec)
                                   if cost>vec[i] or "U" in codes[j])
        pair.append([key,sorted(take)])
    rare=rows(1,"Rare")
    assert sum(n for _,n in rare)==18
    stages=[[codes[i-1],*r] for i,*r in rows(2,"Stages")]
    swaps=[]
    for (i,n,w,d,m,choices),c in rows(3,"Alternatives"):
        assert i in (1,2) and n in (d,2*d) and n<=m and c>0
        assert len(choices)==len(set(map(tuple,choices)))>=3
        assert all(a<b and "U" not in codes[a-1]+codes[b-1] for a,b in choices)
        names=sorted(codes[a-1]+codes[b-1] for a,b in choices)
        swaps.append([codes[i-1],n,w,d,m,names,c])
    for name,*chain in stages:
        assert 0<chain[0]<=chain[1] and sorted(chain[1:],reverse=True)==chain[1:]
        assert sum(row[-1] for row in swaps if row[0]==name)==chain[-1]
    return dict(pair=pair,rare=rare,stages=stages,swap=sorted(swaps))


def tuples(pair):
    # List all ordered label words. At a join one may leave it intact,
    # or change to two different canonical child signatures.
    def norm(s):
        if len(s)<=1:
            return s
        k=len(s)//2
        a,b=norm(s[:k]),norm(s[k:])
        return a+b if a<=b else b+a
    allowed=dict(pair)
    def possible(old):
        if len(old)==2:
            return allowed[norm(old)]
        k=len(old)//2
        keep=set()
        if 'U' not in old:
            keep.add(norm(old))
        for p in possible(old[:k]):
            for q in possible(old[k:]):
                if p!=q:
                    keep.add(norm(q+p))
        return sorted(keep)
    small={}
    for word in product("ABCU",repeat=4):
        w=''.join(word)
        v=possible(w)
        assert v and v==small.setdefault(norm(w),v)
    assert len(small)==55
    hard=sorted([s,l] for s,l in small.items() if 'U' in s and len(l)<3)
    assert len(hard)==2 and set(w for w,_ in hard)=={"AAAU","ABAU"}
    large={}
    for word in product("ABC",repeat=8):
        w=''.join(word)
        v=[t for t in possible(w) if t.count("C")<2]
        assert v and v==large.setdefault(norm(w),v)
    assert len(large)==231
    few=sorted([w,len(v),int(all("C" in x for x in v))] for w,v in large.items())
    narrow=sorted([w,l[0]] for w,l in large.items() if w.count("C")>1 and len(l)==1)
    assert len(narrow)==2
    for w,t in narrow:
        assert w[:4]==w[4:] and w[2:4]=='AC'
        assert w[:2] in ("AA","AB") and t=="AAAB"+w[:4]
    return dict(hard=hard,narrow=narrow,few=few)


def compare(expected,data):
    assert json.dumps(expected,sort_keys=True)==json.dumps(data,sort_keys=True)


def main():
    expected=check_gaps()
    expected.update(tuples(expected["pair"]))
    data=json.loads(Path("a5_blocks.json").read_text(encoding="utf-8"))
    compare(expected,data)
    n=0
    for key in sorted(expected):
        for i in range(3):
            bad=deepcopy(data)
            if i==0:
                bad[key].pop()
            elif i==1:
                bad[key][0][0]=None
            else:
                bad[key][len(bad[key])//2].pop()
            try:
                compare(expected,bad)
            except AssertionError:
                n+=1
            else:
                raise AssertionError("mutation accepted")
    print("Checks on",len(expected["few"]),"eight-letter signatures")
    print("Projection cases",expected["stages"])
    print("Block checks passed. Rejected",n,"mutations.")


if __name__=="__main__":
    main()
