"""Finite, solver-free checks of marked triples. Run with Python 3.11+.

The only branch rule is that a singleton of the reduced grid needs a
different mate. Relations are words equal to 1 in a torsion-free group.
No assumption about the group presented by those words is made.
"""
if not __debug__:
    raise RuntimeError("assertions required")
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
from prior_audit import clean, factors, inv, relator, F, pivot
from mark_audit import table_file, parse, classify, plans
from table_checks import DIGESTS, orbit, evaluate, demanded, marks
from verify_cycle import amenable, reduce_rel

MIX = (3,5,4)
FOUR = (4,4,4)
HERE = Path(__file__).resolve().parent

def tables(size):
    blob=table_file(size).read_bytes().replace(b'\r\n',b'\n')
    assert sha256(blob).hexdigest()==DIGESTS[size]
    rows=tuple(map(parse,blob.decode('ascii').splitlines()))
    assert len(rows)=={MIX:1336, FOUR:730}[size]
    return rows

def earlier(size):
    return (set(range(8))|set(range(149,262))) if size==MIX else (
           set(range(6,11))|set(range(16,29))|set(range(127,730)))

def intervals(indices):
    a=sorted(indices)
    ans=[]
    for x in a:
        if not ans or x>ans[-1][1]+1:ans.append([x,x])
        else:ans[-1][1]=x
    return ','.join(str(x) if x==y else f'{x}-{y}' for x,y in ans)

def rename(word):
    key={}
    return tuple((1 if i>F else -1)*key.setdefault(abs(i-F),len(key)+1) for i in word)

@lru_cache(maxsize=40000)
def small(word):
    # Called only when the ENTIRE normalized grid uses at most two generators.
    return bool(amenable(reduce_rel(rename(word))))

def subst(data,p,j):
    u=p[j:j+1]
    assert (p+inv(p)).count(u)==1
    v=p[j+1:]+p[:j]
    return tuple([clean(w.replace(inv(u),v).replace(u,inv(v))) for w in L] for L in data)

def simplify(size,pair):
    data=factors(*orbit(pair),size)
    steps=[]
    while True:
        yes,no=demanded(size,pair,data)
        if (yes|{b''})&no:break
        opts=[]
        for w in sorted(yes):
            for j,a in enumerate(w):
                if (w+inv(w)).count(a)!=1:continue
                d=subst(data,w,j)
                cost=sum(len(x) for L in d for x in L)+sum(map(len,demanded(size,pair,d)[0]))
                opts.append((cost,len(w),w,j,d))
        if not opts:break
        _,_,w,j,data=min(opts)
        steps.append(([i-F for i in w],j))
    # Replay through the independent checker, including all nonidentity promises.
    return evaluate(size,pair,steps)

def rank(data):
    return len({abs(x-F) for L in data for w in L for x in w})

def power_relations(A):
    for a,b,c in permutations(A):
        h=a+inv(b)
        g=c+inv(a)
        for tail in (g,inv(g)):
            yield relator(h+g+inv(h)+tail)

def mate_sets(data):
    grid=Counter(clean(a+b+c) for a,b,c in product(*data))
    for w,n in grid.items():
        if n==1:
            yield {relator(inv(w)+v) for v in grid if v!=w}

def partners(size,pair,data,yes,no):
    # A marked double needs a partner. The three-row marks of FOUR
    # require two. In particular there is no conditional rule at 0 or 5.
    for A,B,C,lifts,avoid in marks(size,pair,data):
        i,j=lifts[0]
        p=A[i]+B[j]
        choices=[]
        for c in C:
            block={relator(inv(p+c)+a+b+d) for a,b,d in product(A,B,C) if d!=c}
            if not (block & yes):
                choices.append(block)
        need=len(lifts)-1
        if len(choices)<need:return False
        # A true word that leaves fewer than need possible partners is forbidden.
        counts=Counter(t for L in choices for t in L)
        no.update(t for t,n in counts.items() if len(choices)-n<need)
    return True

def inspect(size,pair):
    if size==MIX and pair[0] in (('01','12','20'),('01','21','20')):return 'triangle'
    data=simplify(size,pair)
    if data is None:return 'substitution'
    yes,no=demanded(size,pair,data)
    yes.add(b'')
    if size==MIX:no.update(power_relations(data[0]))
    if yes&no:return 'conjugation'
    if not partners(size,pair,data,yes,no):return 'partners'
    r=rank(data)
    if r<2 or (r==2 and any(small(w) for w in yes)):return 'amenable'
    if any(not (S-no) or (r==2 and all(map(small,S-no))) for S in mate_sets(data)):
        return 'no-mate'
    return f'open-rank-{r}'

def run():
    for size in (MIX,FOUR):
        rows=tables(size)
        old=earlier(size)
        out=defaultdict(list)
        for i,pair in enumerate(rows):
            assert tuple(map(classify,pair)) in plans(size)
            if i not in old:out[inspect(size,pair)].append(i)
        known=set(old)
        for key,ids in sorted(out.items()):
            if not key.startswith('open'):
                print(size,key,len(ids),intervals(ids))
                known.update(ids)
            else:print(size,key,len(ids))
        print(size,'old',len(old),'new',len(known-old),'remaining',len(rows)-len(known))
        print(size,'open',intervals(set(range(len(rows)))-known),flush=True)
if __name__=='__main__':run()
