"""Independent conjugacy verification on the E7 and E8 root sets. No candidate imports.
Small classes by conjugating permutations. Large classes by counting equivariant
isometries of the root set. See Certificates.md, C1 for the exhaustion argument."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from pathlib import Path
from math import lcm
from collections import Counter,defaultdict
import json
DB=json.loads((Path(__file__).parent/'weyl.json').read_text(encoding='utf8'))
def check(n):
    name='E'+str(n)
    # unlabelled arms of lengths 1, 2, n-4, branch at root 4 (1-based)
    edges=[(0,2),(1,3),(2,3)]+[(j,j+1) for j in range(3,n-1)]
    adj=[[] for i in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def cor(v):
        return tuple(2*v[i]-sum(v[k] for k in adj[i]) for i in range(n))
    def ref(v,j):
        x=list(v)
        x[j]-=cor(v)[j]
        return tuple(x)
    R=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    hits=set(R)
    for v in R:
        for j in range(n):
            w=ref(v,j)
            if w not in hits:
                R.append(w)
                hits.add(w)
    N=len(R)
    assert N=={7:126,8:240}[n]
    deg={7:[2,6,8,10,12,14,18],8:[2,8,12,14,18,20,24,30]}[n]
    from math import prod
    W=prod(deg)
    D=[[sum(a*b for a,b in zip(cor(v),w)) for v in R] for w in R]
    S=[bytes(R.index(ref(v,j)) for v in R) for j in range(n)]
    def table(p):return p+bytes(range(N,256))
    unit=bytes(range(N))
    def evaluate(word):
        p=unit
        for j in word:
            steps=[j-1] if j else (range(n) if n==8 else reversed(range(n)))
            for k in steps:p=S[k].translate(table(p))
        return p
    def invariant(p):
        count=Counter()
        for i in unit:
            a=i
            row=[]
            while True:
                a=p[a]
                row.append(D[i][a])
                if a==i: break
                assert len(row)<N
            count[tuple(row)]+=1
        return tuple(sorted(count.items()))
    def central(p,other):
        # Ordered images of a simple basis. The full matrices of pairings for
        # k=0,1 certify an isometry intertwining p and other. More k prune.
        def data(t):
            a=unit
            ps=[]
            while True:
                ps.append(a)
                a=a.translate(table(t))
                if a==unit:break
            return [[int.from_bytes(bytes(2+D[h[i]][j] for h in ps),'big')
                     for j in unit] for i in unit]
        B=data(other)
        A=B if other==p else data(p)
        slots=[]
        blocks=defaultdict(int)
        for i in unit:
            row=defaultdict(int)
            for j,v in enumerate(B[i]): row[v]|=1<<j
            slots.append(row)
            blocks[B[i][i]]|=1<<i
        def search(choices):
            k=min(choices,key=lambda i:choices[i].bit_count())
            mask=choices[k]
            if len(choices)==1:return mask.bit_count()
            rest=[(j,A[k][j],choices[j]) for j in choices if j!=k]
            total=0
            while mask:
                b=mask & -mask
                mask-=b
                row=slots[b.bit_length()-1]
                new={}
                for j,x,old in rest:
                    m=old & row.get(x,0)
                    if not m:break
                    new[j]=m
                else:total+=search(new)
            return total
        return search({i:blocks[A[i][i]] for i in range(n)})
    small=set()
    others=defaultdict(list)
    direct=iso=ambiguous=0
    for i,(sz,o,word) in enumerate(DB[name]):
        p=evaluate(word)
        inv=invariant(p)
        assert lcm(*(len(s) for s,c in inv))==o
        # Different invariants prove nonconjugacy, irrespective of table sizes.
        if sz<24000:
            assert p not in small
            Q=[p]
            small.add(p)
            st=[table(s) for s in S]
            for z in Q:
                t=table(z)
                for s,u in zip(S,st):
                    y=s.translate(t).translate(u)
                    if y not in small:
                        small.add(y)
                        Q.append(y)
            assert len(Q)==sz
            direct+=1
        else:
            c=central(p,p)
            assert c*sz==W,(i,c,sz)
            for q in others[inv]:
                assert central(p,q)==0
                ambiguous+=1
            others[inv].append(p)
            iso+=1
        print(name,i+1,sz,o,flush=True)
    assert sum(row[0] for row in DB[name])==W
    print(name,'OK',W,'small classes',direct,'centralizer counts',iso,'extra isometry exclusions',ambiguous,flush=True)
if __name__=='__main__':
    assert __debug__
    for n in (7,8):check(n)
