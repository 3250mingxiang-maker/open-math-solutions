"""Test a proposed local distribution against exact overlap and extension constraints."""
from brick import clauses,moves,d6,fast54
from fractions import Fraction
from collections import Counter,defaultdict
from pathlib import Path
from itertools import product
import json,sys
F=[(0,0),(1,0),(2,0),(2,1),(1,1),(0,1)]
def translate(S,d):
    return [(x+d[0],y+d[1]) for x,y in S]
Q=sorted({p for d in [(0,0),*moves] for p in translate(F,d)})
G=sorted({p for d in [(0,0),*moves] for p in translate(Q,d)})
L=[(0,0)]+moves
H=sorted({p for d in L for p in translate(G,d)})
def make_proj(S,T):
    return fast54([T.index(v) if v in T else -1 for v in S])
def unpack(w,S):
    return {v for i,v in enumerate(S)if (w>>i)&1}
def expanded(D):
    T=[fast54(a)for a in d6(G)]
    R=Counter()
    for w,n in D.items():
        for f in T:R[f(w)]+=n
    return R
def projection(D):
    f=[make_proj(translate(G,d),G)for d in moves]
    for i,d in enumerate(moves):
        left=Counter()
        right=Counter()
        mask=f[i]((1<<54)-1)
        for w,n in D.items():
            left[mask&w]+=n
            right[f[i](w)]+=n
        assert left==right,(i,len(left),len(right),len(left-right))
    print('exact balance on all six overlaps, keys in one orientation',len(left))
def rings(D):
    M=[sum(1<<H.index(v) for v in translate(G,d))for d in L]
    maps=[make_proj(translate(G,d),H) for d in L]
    mats=[defaultdict(list) for _ in M]
    V=clauses(H)
    for j,mask in enumerate(M):
        for w in D:
            v=maps[j](w)
            mats[j][v&M[0]].append((w,v))
    def fill(j,z,items):
        if j==7:
            if all(z&r for r in V):yield tuple(items)
            return
        used=maskbefore[j]
        for w,v in mats[j][z&M[j]&M[0]]:
            if (z^v)&used&M[j]:continue
            items.append(w)
            yield from fill(j+1,z|v,items)
            items.pop()
    maskbefore=[];a=0
    for m in M:maskbefore.append(a);a|=m
    assert a==(1<<len(H))-1
    return {w:list(fill(1,maps[0](w),[w])) for w in D}
def consistency(A):
    active={w for w in A}
    while active:
        U={w for w in active if any(all(x in active for x in t)for t in A[w])}
        print('ring consistency',len(active),'->',len(U))
        if U==active:break
        active=U
    return active
def test(d):
    C=clauses(G)
    assert all(0<=w<1<<54 and n>0 and all(w&r for r in C)for w,n in d.items())
    a=sum(n*len(unpack(w,G)&set(F))for w,n in d.items())
    m=sum(d.values())
    print('patterns',len(d),'mass',m,'face weight',a,'density',Fraction(a,6*m))
    A=expanded(d)
    print('expanded',len(A),'total',sum(A.values()))
    projection(A)
    if '--with-charge' in sys.argv:
        import mmap,hashlib,struct
        with open('energy.bin','rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
            assert hashlib.sha256(data).hexdigest()=='deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d'
            raw=0
            for d0 in L:
                embed=make_proj(G,translate(Q,d0))
                for w,n in A.items():
                    val=struct.unpack_from('<i',data,4*embed(w))[0]
                    assert val!=10**9
                    raw+=n*val
            avg=Fraction(raw,sum(A.values()))
            assert avg==1381800 and Fraction(18,43)+avg/917809200==Fraction(305,726)
            print('direct weighted raw average',avg)
    R=rings(A)
    print('rings',Counter(map(len,R.values())))
    return consistency(R)
if __name__=='__main__':
    inp=sys.argv[1] if len(sys.argv)>1 else 'dual_probe.json'
    d=json.loads(Path(inp).read_text())
    if len(d[0])==3:
        M=int(sys.argv[2]) if len(sys.argv)>2 else 121
        D=Counter()
        for w,c,x in d:
            n=round(x*M)
            if n:D[w]+=n
    else:D=dict(d)
    active=test(D)
    if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps(sorted(D.items()))+'\n')
