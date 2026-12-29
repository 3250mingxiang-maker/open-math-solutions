"""Search A_n via symmetric class product graphs. See solution.md.
A successful run certifies every assigned edge by a nonzero Frobenius
sum or an explicit product. A failed randomized search is inconclusive.
"""
import argparse, json, random, sys, time
from math import factorial
from pathlib import Path
from itertools import permutations
from class_math import ClassMath, P, labels, split, z, np

def parity(a):
    # sign from number of cycles
    used = [False]*len(a)
    s = 1
    for i in range(len(a)):
        if not used[i]:
            s = -s
            while not used[i]:
                used[i] = True
                s = -s
                i = a[i]
    return s

def label(a):
    n = len(a)
    seen = [False]*n
    types = []
    for i in range(n):
        if not seen[i]:
            cycle = []
            while not seen[i]:
                seen[i] = True
                cycle.append(i)
                i = a[i]
            types.append(cycle)
    t = tuple(sorted(map(len,types),reverse=True))
    if not split(t):
        return (t,0)
    types.sort(key=len,reverse=True)
    return (t,parity([i for cyc in types for i in cyc]))

def representative(L):
    t,s = L
    g = list(range(sum(t)))
    start = 0
    for d in t:
        g[start:start+d] = list(range(start+1,start+d))+[start]
        start += d
    if s==-1:
        return conjugate(g,[1,0]+list(range(2,len(g))))
    return tuple(g)

def invert(g):
    a = [0]*len(g)
    for i,j in enumerate(g):
        a[j] = i
    return tuple(a)

def conjugate(g,u):
    a = [0]*len(g)
    for i,j in enumerate(g):
        a[u[i]] = u[j]
    return tuple(a)

def match(rows):
    """Augmenting paths. If failure, return exact deficient left set."""
    r_to_l = {}
    for x in range(len(rows)):
        reached = set()
        def aug(i):
            if i in reached: return False
            reached.add(i)
            for j in rows[i]:
                if j not in r_to_l or aug(r_to_l[j]):
                    r_to_l[j] = i
                    return True
            return False
        if not aug(x):
            nbr = set().union(*(set(rows[i]) for i in reached))
            assert len(nbr)<len(reached)
            return None,(sorted(reached),sorted(nbr))
    return {i:j for j,i in r_to_l.items()},None

def direct_test(n):
    # Enumerate all even permutations and compute centralizer-sized checks.
    M = ClassMath(n,0)
    ids = {l:i for i,l in enumerate(M.L)}
    members = [[] for _ in M.L]
    for g in permutations(range(n)):
        if parity(g)==1:
            members[ids[label(g)]].append(g)
    reps = list(map(representative,M.L))
    assert list(map(label,reps)) == M.L
    for i,(t,s) in enumerate(M.L):
        assert len(members[i])*z(t)*(2 if s else 1) == factorial(n)
    failures = []
    for c,g in enumerate(reps):
        graph=[]
        for x,elems in enumerate(members):
            counts = [0]*M.q
            for a in elems:
                b = invert(a)
                counts[ids[label(tuple(b[i] for i in g))]] += 1
            graph.append([i for i,k in enumerate(counts) if k])
            for y,num in enumerate(counts):
                # S = 2 n! sum_A.  |A|=n!/2.
                assert num*factorial(n)**2==M.entry(x,y,c)*len(elems)*len(members[y])
        perm,ob = match(graph)
        if ob is not None:
            failures.append((M.L[c], [M.L[i] for i in ob[0]], [M.L[i] for i in ob[1]]))
        else:
            assert sorted(perm.values())==list(range(M.q))
    assert bool(failures) == (n==4)
    print('brute',n,'order',factorial(n)//2,'classes',M.q,'failures',failures,flush=True)

def scan(n,seed=1912,check=False):
    start = time.perf_counter()
    M = ClassMath(n)
    tabtime=time.perf_counter()-start
    L=M.L
    k=len(L)
    D=M.loops()
    looptime=time.perf_counter()-start-tabtime
    ids={l:i for i,l in enumerate(L)}
    reps=[representative(l) for l in L]
    assert list(map(label,reps))==L
    inv=[invert(g) for g in reps]
    rng=random.Random(seed+n)
    base=list(range(n))
    stats=dict(n=n,classes=k,representative_targets=len(M.types),certified_rows=0,
               diagonal=0,swaps=0,trial_products=0,fallback=0,worst_missing=0)
    for c,(t,s) in enumerate(L):
        if s==-1: continue   # transport the full certificate by odd conjugation
        if c==k-1:          # target 1, take inversion
            assert all(label(inv[i]) in ids for i in range(k))
            assert len(set(map(label,inv)))==k
            stats["certified_rows"]+=k
            continue
        good=D[c].tolist()
        bad=[i for i in reversed(range(k)) if not good[i]]
        stats['worst_missing']=max(stats['worst_missing'],len(bad))
        perm=list(range(k))
        used=set()
        prod_count=0
        def draw(x):
            nonlocal prod_count
            prod_count+=1
            u=base.copy()
            rng.shuffle(u)
            if s and parity(u)<0: u[0],u[1]=u[1],u[0]
            h=conjugate(reps[c],u)
            a=inv[x]
            return ids[label(tuple(a[i] for i in h))]
        # Each accepted draw is an actual Y = X^-1 C. If X Y contains C,
        # Y X does too. The two edges can both be used.
        stuck=[]
        for x in bad:
            for trial in range(24):
                y=draw(x)
                if good[y] and y not in used:
                    used.add(y)
                    perm[x]=y
                    perm[y]=x
                    break
            else: stuck.append(x)
        if stuck:
            stats['fallback']+=1
            # Keep the explicit edges. Grow the graph with extra symmetric
            # edges and rematch by alternating paths.
            rows=[[i] if good[i] else [] for i in range(k)]
            for x in bad:
                y=perm[x]
                if y!=x:
                    rows[x].insert(0,y)
                    rows[y].insert(0,x)
            for attempts in [8,32,128,512]:
                for x in bad:
                    for _ in range(attempts):
                        y=draw(x)
                        if y not in rows[x]:
                            rows[x].append(y)
                            if y!=x: rows[y].append(x)
                p,ob=match(rows)
                if ob is None: break
            if ob is not None:
                raise RuntimeError(('inconclusive',n,L[c],ob))
            perm=[p[i] for i in range(k)]
            assert all(perm[i] in rows[i] for i in range(k))
        else:
            assert all(good[x] or perm[x]!=x for x in range(k))
        assert sorted(perm)==list(range(k))
        if check:
            exact=ClassMath(n,0) if c==0 else exact
            assert all(exact.entry(i,perm[i],c)>0 for i in range(k))
        stats['trial_products']+=prod_count
        stats['diagonal']+=sum(i==j for i,j in enumerate(perm))
        stats['swaps']+=len(used) if not stuck else 0
        stats['certified_rows']+=k
    assert stats['certified_rows']==k*len(M.types)
    stats['seconds']=round(time.perf_counter()-start,3)
    stats['table_seconds']=round(tabtime,3)
    stats['loop_seconds']=round(looptime,3)
    print(json.dumps(stats),flush=True)
    return stats

if __name__=="__main__":
    if not __debug__: raise RuntimeError('Use Python with assertions enabled')
    sys.setrecursionlimit(50000)
    arg=argparse.ArgumentParser()
    arg.add_argument('--lo',type=int,default=5)
    arg.add_argument('--hi',type=int,default=20)
    arg.add_argument('--brute',action='store_true')
    arg.add_argument('--out',type=Path)
    args=arg.parse_args()
    if args.brute:
        for n in range(4,9): direct_test(n)
    results=[]
    for n in range(args.lo,args.hi+1):
        results.append(scan(n,check=n<=13))
        if args.out: args.out.write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
