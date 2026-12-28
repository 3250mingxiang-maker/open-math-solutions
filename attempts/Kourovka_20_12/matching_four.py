"""Compatibility of the exact first grid and the remaining 354 marks.
Read the audited residual list. No group or SAT solver is used here.
"""
if not __debug__:raise RuntimeError('assertions required')
from itertools import permutations,combinations,product
from collections import defaultdict,Counter
from pathlib import Path
import json
from audit_five import parse
from active_tables import cells, parse as marked
ROWS=range(3);MID=range(5);LAST=range(4)
PARTS=[((0,i),tuple(j for j in (1,2,3) if j!=i)) for i in (1,2,3)]
PAIRS=set(combinations(ROWS,2))
PENDING={8,9,10,11,28,30,33,34,35,49,57,58,59,61,62,63,64,65,67,68,69,70,71,72,105,119,121,122,123,124,125,126,128}
def key(e):return tuple(sorted(e))
def pair(e):return tuple(i for i,j in e)
def cols(e):return frozenset(j for i,j in e)
def catalog():
    T=list(map(marked,Path('marks-354.txt').read_text().splitlines()))
    W=defaultdict(dict)
    for n in sorted(PENDING):
        L,D=T[n]
        assert len(D)==2
        for f,g in product(permutations(ROWS),permutations(MID)):
            P=frozenset(key((f[i],g[j]) for i,j in e) for e in cells(L))
            Q=key(key(g[j] for j in d) for d in D)
            assert W[P].setdefault(Q,n)==n
    return W
def middle(d):return key(key(cols(e)) for e in d)
def rep(q):return frozenset(((2*i,j),(2*i+1,k)) for i,(j,k) in enumerate(q))
def edges(q):
    # All permutations of the four last entries for the two fixed pairs.
    for g in permutations(LAST):
        yield frozenset(key((g[i],j) for i,j in e) for e in rep(q))
def solve(E,W):
    U=set().union(*E)
    def allow(e):return frozenset(i for i in ROWS if all((i,j) not in U for c,j in e))
    result=[]
    for n in range(3,len(E)+1):
        for S in combinations(E,n):
            if set(map(pair,S))!=PAIRS:continue
            Ls=[frozenset(T) for T in combinations(S,3) if set(map(pair,T))==PAIRS]
            opts=set.intersection(*(set(W[L]) for L in Ls))
            base=[rep(q) for q in sorted(opts) if all(map(allow,rep(q)))]
            covers={t for d in base for t in edges(middle(d))}
            Dlist=sorted(covers,key=lambda t:sorted(t))
            def local(F):
                if len(set().union(*F))!=2*len(F):return False
                hits=Counter(map(pair,F))
                if max(hits.values())>3:return False
                if any(all(e in hits for e in combinations(t,2)) for t in combinations(LAST,3)):return False
                if any(frozenset([a,b]) not in covers for a,b in combinations(F,2)
                       if set(pair(a)).isdisjoint(pair(b))):return False
                blocked=[{j for e in F for c,j in e if c==u} for u in LAST]
                for p in PAIRS:
                    if sum(cols(e).isdisjoint(z) for e in S for z in blocked if pair(e)==p)<2:return False
                return True
            good=set();large=set()
            for d in base:
                if not local(d):continue
                # Deleting the only possible partner at a marked label
                # requires a new matching that avoids that label.
                required=[e for e in d if len(allow(e))==1]
                def works():
                    if not required:return True
                    for d1 in Dlist:
                        if required[0] in d1:continue
                        f=d|d1
                        if not local(f):continue
                        if len(required)==1 or required[1] not in d1:return True
                        for d2 in Dlist:
                            if required[1] in d2:continue
                            if local(f|d2):return True
                    return False
                if not works():continue
                good.add(d)
                for T in combinations(S,3):
                    missing=set(MID)-set().union(*(cols(t) for t in T))
                    if len(missing)==1 and any(missing<=cols(e) and len(allow(e))>=2 for e in d):
                        large.add(d)
            result.append((S,Ls,base,good,large))
    return result
def audit():
    W=catalog();G=json.loads(Path('five-grids.json').read_bytes())
    possible=set();out=set();gain=set();tall=set()
    for i,(s,typ,*_) in enumerate(G):
        if typ!='forest':continue
        E=parse(s)
        models=solve(E,W)
        ix={W[L][middle(d)] for S,Ls,base,good,large in models for L in Ls for d in good}
        bigger={W[L][middle(d)] for S,Ls,base,good,large in models for L in Ls for d in large}
        if not ix:out.add(i)
        elif not bigger:gain.add(i)
        possible|=ix;tall|=bigger
        print('GRID',i,'matching counts',[(len(B),len(D),len(F)) for _,__,B,D,F in models],
              'possible indices',*sorted(ix))
    assert possible==PENDING
    assert out=={28,48,60,74,94,105}
    print('PASS 37 forest grids, excluded',*sorted(out),'left',37-len(out))
    print('PASS smaller deletions on',len(gain),'grids',*sorted(gain))
    print('PASS smaller deletions on',len(possible-tall),'markings',*sorted(possible-tall))
    print('PASS remaining markings',len(possible))
if __name__=='__main__':audit()
