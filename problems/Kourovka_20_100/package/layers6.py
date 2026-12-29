"""Small exhaustive checks of the layered walk construction, including
unbalanced junctions. These are regression tests, not the density certificate.
"""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from checks5 import restore, colors

def local(incoming,outgoing):
    if len(incoming)<=len(outgoing):
        return [tuple(zip(incoming,seq)) for seq in permutations(outgoing,len(incoming))]
    return [tuple(zip(seq,outgoing)) for seq in permutations(incoming,len(outgoing))]

def paired_paths(E,connections):
    for j in range(1,len(connections)+2):
        for e in E:
            if j>1 and e in connections[j-2].values():continue
            path=[e]
            for f in connections[j-1:]:
                if path[-1] not in f:break
                path.append(f[path[-1]])
            yield path

def test_path(path,N,m,cols,old):
    X=set(range(m));B=set(range(m+1));M=dict(enumerate(cols))
    assert all(a[1]==b[0] for a,b in zip(path,path[1:]))
    seq=[path[0][0]]+[e[1] for e in path]
    tint=[(i+cols[j])%N for i,j in path]
    assert not old.intersection(tint)
    V,W=[sum(comb(t,2) for t in Counter(z).values()) for z in (seq,tint)]
    kept=[seq.index(v)==i for i,v in enumerate(seq)]
    partial={i:b for i,b in M.items() if i not in seq}
    used=set()
    for pos,((i,j),c) in enumerate(zip(path,tint)):
        if kept[pos] and kept[pos+1] and c not in used:
            partial[i]=cols[j]
            used.add(c)
    assert len(path)-len(used)<=2*V+W
    flips=restore(partial,X,B,N)
    now=colors(partial,N)
    assert used<=now and len(now-old)<=len(seq)
    # Delta = old used minus new used. The l1 norm is the exact worst case
    # over every real projection in [-1,1] for this path.
    gap=Counter(old);gap.subtract(now)
    gap.subtract((v+cols[v])%N for v in seq)
    gap.update(tint)
    assert sum(map(abs,gap.values()))<=1+4*V+2*W
    return V,W,seq,flips

def test():
    cases=unequal=worlds=paths=repeatv=repeatc=changes=0
    k=3
    for N in range(3,8):
        for m in range(2,min(N,5)):
            for cols in permutations(range(m+1),m):
                old=colors(dict(enumerate(cols)),N)
                if len(old)!=m:continue
                E=[(i,j) for i in range(m) for j,b in enumerate(cols) if (i+b)%N not in old]
                incoming=[[e for e in E if e[1]==v] for v in range(m)]
                outgoing=[[e for e in E if e[0]==v] for v in range(m)]
                options=[local(A,B) for A,B in zip(incoming,outgoing)]
                pairings=[dict(t for group in opt for t in group) for opt in product(*options)]
                assert len(pairings)<=1296
                cases+=1
                unequal+=any(len(a)!=len(b) for a,b in zip(incoming,outgoing))
                target=[k*max(len(a),len(b))+min(len(a),len(b)) for a,b in zip(incoming,outgoing)]
                sums=[0,0]
                for joins in product(pairings,repeat=k-1):
                    worlds+=1
                    visits=Counter();all_arcs=Counter()
                    for path in paired_paths(E,joins):
                        paths+=1
                        v,w,seq,flips=test_path(path,N,m,cols,old)
                        repeatv+=int(v>0);repeatc+=int(w>0)
                        changes+=flips
                        visits.update(seq);all_arcs.update(path)
                        sums[0]+=v;sums[1]+=w
                        assert (len(path)+1)**2<=(k+3)*len(path)
                    assert all_arcs==Counter({e:k for e in E})
                    assert [visits[i] for i in range(m)]==target
                assert max(sums)<=len(pairings)**(k-1)*m*comb(k,2)
    assert min(unequal,repeatv,repeatc,changes)>0
    print('PASS layers',k,'matched arrays',cases,'unbalanced',unequal,'pairings',worlds)
    print('PASS walks',paths,'repeated vertex',repeatv,'repeated color',repeatc,'reflections',changes)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    test()
