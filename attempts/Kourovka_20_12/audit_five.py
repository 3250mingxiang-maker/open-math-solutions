"""Verify all full (3,5) grids and all finite padding witnesses from scratch.

No use of the search code, a group normal form, a SAT engine or a solver log.
The subgroup may be any quotient realizing the prescribed exact fibers.
"""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
from itertools import combinations,permutations,product,chain
from collections import Counter,defaultdict
from hashlib import sha256
import json
R=range(3);M=range(5)
cells=set(product(R,M))
def parse(s):
    parts=s.split()
    assert all(len(t) in (4,6) for t in parts)
    out=tuple(tuple(zip(map(int,t[::2]),map(int,t[1::2]))) for t in parts)
    assert set(chain.from_iterable(out))<=cells
    return out

def key(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))

def cover(tables):
    # Work with all labelled arrays having the cell (0,0) paired with
    # (1,1) as an exact double. Any grid has such a relabeling.
    target=((0,0),(1,1))
    def double(i,j):
        return [((i,a),(j,b)) for a in M for b in M if a!=b]
    def possible(g):
        if len(set(chain.from_iterable(g)))!=sum(map(len,g)):return False
        occupied={}
        for i,e in enumerate(g):
            for c,d in combinations(sorted(j for _,j in e),2):
                if (c,d) in occupied:return False
                occupied[c,d]=i
        for a,b,c in combinations(M,3):
            colors={occupied.get(t) for t in ((a,b),(a,c),(b,c))}
            if len(colors)==3 and None not in colors:return False
        return True
    expected=set()
    for h,k in product(double(0,2),double(1,2)):
        head=(target,h,k)
        if not possible(head):continue
        left=sorted(cells-set(chain.from_iterable(head)))
        expected.add(key(head))
        extras=[]
        for n in (2,3):
            for e in combinations(left,n):
                if n==len({i for i,j in e})==len({j for i,j in e}) and possible(head+(e,)):
                    expected.add(key(head+(e,)))
                    if n==2:extras.append(e)
        for a,b in combinations(extras,2):
            g=head+(a,b)
            if possible(g):expected.add(key(g))
    found=set()
    for es in tables:
        orbit=set()
        for p,q in product(permutations(R),permutations(M)):
            transformed=key([[(p[i],q[j]) for i,j in e] for e in es])
            if target in transformed:orbit.add(transformed)
        assert orbit and found.isdisjoint(orbit)
        found.update(orbit)
    assert expected==found
    return len(found)

def linked(edges,D):
    t={min(D)}
    for _ in D:
        for e in edges:
            used={j for i,j in e}&D
            if used&t:t|=used
    return t==D

def verify_survivor(code,es):
    assert all(len(e)==2 for e in es)
    sites=[{j for i,j in e} for e in es]
    for n in range(1,len(sites)+1):
        for subset in combinations(sites,n):
            touched=set().union(*subset)
            if touched!=set(M):
                assert len(touched)>n
    if code=='forest':
        # Incidence inequality on every possible set of sources.
        assert len(es) in (3,4)
        for flags in product((0,1),repeat=len(es)):
            touched=set().union(*(s for s,t in zip(sites,flags) if t))
            assert 4*len(touched)>=5*sum(flags)
            assert not sum(flags) or len(touched)>sum(flags)
        return
    assert code=='cycle' and len(es)==5
    assert linked(es,set(M)) and all(sum(i in e for e in sites)==2 for i in M)
    U=cells-set(chain.from_iterable(es))
    singles=[{j for i,j in U if i==r} for r in R]
    assert list(map(len,singles))==[1,2,2] and singles[1].isdisjoint(singles[2])
    D=singles[1]|singles[2]
    assert len(D)==4 and linked(es,D) and 12-sum(s<=D for s in sites)==9

def replay(es,code,depth,selected):
    assert depth in range(4) and selected and all(type(i)==int for i in selected)
    # Vertices are allocated for all positions independently of possible
    # equalities. Merge edges in both directions only for a common label.
    nxt=[];adj=[]
    def node():
        n=len(nxt);nxt.append(n);adj.append({});return n
    def rep(a):
        while nxt[a]!=a:a=nxt[a]
        return a
    def identify(a,b):
        pending=[(a,b)]
        while pending:
            i,j=map(rep,pending.pop())
            if i==j:continue
            if len(adj[i])<len(adj[j]):i,j=j,i
            nxt[j]=i
            for w,v in adj[j].items():
                if w in adj[i]:pending.append((v,adj[i][w]))
                else:adj[i][w]=v
    def edge(v,w):
        u=rep(v)
        if w not in adj[u]:
            z=node()
            adj[u][w]=z
            adj[z][-w]=u
        return rep(adj[u][w])
    empty=node()
    xids={}
    def walk(path,curr,d):
        if d<0:return
        for i in (3,2,1):
            if path and i==path[-1]:continue
            x=edge(curr,-i)
            xids[path+(-i,)]=x
            if d:
                for h in (1,2,3):
                    if h!=i:walk(path+(-i,h),edge(x,h),d-1)
    walk((),empty,depth)
    assert len(xids)==4**(depth+1)-1
    X=[xids[w] for w in sorted(xids,key=lambda p:(len(p),p))]
    assert len(selected)==len(set(selected)) and 0<=min(selected)<=max(selected)<len(X)
    table=[{(i,j):edge(edge(x,i+1),j+4) for i,j in cells} for x in X]
    for t in table:
        for e in es:
            for v in e[1:]:identify(t[e[0]],t[v])
    U=cells-set(chain.from_iterable(es))
    T=[{v:rep(table[k][v]) for v in cells} for k in selected]
    if code=='collapse':
        assert len(T)==1 and len(set(T[0].values()))<len(U)+len(es)
    elif code=='row':
        assert any(rep(edge(X[k],i+1))==rep(empty) for k in selected for i in R)
        allowed={rep(edge(empty,j+4)) for j in M}
        allowed.update(t[v] for v in U for t in T)
        for t in T:assert set(t.values())<=allowed
    else:
        assert code=='dual'
        for b,d in combinations(M,2):
            rows=[a for a in R if (a,b) in U and (a,d) in U]
            assert len(rows)<=1
            if not rows:continue
            a,=rows
            for t in T:
                assert any(t[a,j]==u[v] for j in (b,d) for u in T for v in cells if v!=(a,j))

def audit():
    data=Path(__file__).with_name('five-grids.json').read_text(encoding='ascii')
    rows=json.loads(data)
    grids=[parse(s) for s,*_ in rows]
    assert len(grids)==106
    print('PASS full grids, orbits',len(grids),'labelled with fixed double',cover(grids))
    print('SHA256',sha256(data.encode('ascii')).hexdigest())
    counts=Counter();cycles=[]
    for k,(es,(s,reason,d,ids)) in enumerate(zip(grids,rows,strict=True)):
        counts[reason]+=1
        if reason in ('forest','cycle'):
            assert d==0 and not ids
            verify_survivor(reason,es)
            if reason=='cycle':cycles.append((k,s))
        elif reason=='square':
            assert not ids and d==0 and s=='0011 0122 0324 1223 1421'
        else:replay(es,reason,d,ids)
    assert cycles==[(57,'0011 0112 0322 0423 1420'),(91,'0011 0213 0123 0422 1024')]
    print('PASS cases',dict(sorted(counts.items())))
    print('PASS forest edge counts',dict(Counter(len(es) for es,row in zip(grids,rows) if row[1]=='forest')))
    print('PASS surviving circuits',cycles)
    print('PASS proper-subset incidence condition on every surviving grid')
    print('PASS largest multiplier list',max(len(q[3]) for q in rows),'max radius',max(q[2] for q in rows))
    for code in ('row','dual'):
        k=next(i for i,t in enumerate(rows) if t[1]==code and len(t[3])>1)
        try:replay(grids[k],code,rows[k][2],rows[k][3][:1])
        except AssertionError:continue
        raise RuntimeError('accepted a truncated witness')
    print('PASS both truncated-witness controls')
if __name__=='__main__':audit()
