"""Replay of the Round 3 conditional discharging certificate. Integer checks only.
Default: regenerate the first layer and then check the new table.
--reuse-first is for testing after a full first-layer replay in the same directory.
--two-parts uses two CPU processes, for even and odd representative indices.
"""
from pathlib import Path
from fractions import Fraction as F
import json,sys,hashlib,subprocess
from faces import G,Q,translated
from brick import d6,rotate,clauses
if not __debug__:raise SystemExit('enable assertions')
L=1381796
T=6750000-L
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def geometry():
    d=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    X=[translated(G,v)for v in d]
    assert len(G)==54 and len(clauses(G))==156
    assert all(set(map(rotate,X[i]))==set(X[(i+1)%6])for i in range(6))
    p=d6(G)
    assert all(G[p[6][i]]==(2-x,y)and G[p[9][i]]==(x,1-y)and G[p[3][i]]==(2-x,1-y)
               for i,(x,y)in enumerate(G))
    H=set(G).union(*map(set,X))
    assert len(H)==96
    # Every edge current sees the same two endpoints and the two common neighbors.
    for j in range(6):
        assert H.intersection(translated(H,d[j]))==set(G).union(X[j],X[(j+1)%6],X[(j+5)%6])
        assert len(H.intersection(translated(H,d[j])))==80
    m=[sum(1<<G.index(v)for v in G if v in S)for S in X]
    def select(S,mask):return [v for i,v in enumerate(S)if (mask>>i)&1]
    for j in range(6):
        assert m[j].bit_count()==42
        assert select(G,m[j])==select(X[j],m[(j+3)%6])
        for a in (-1,1):
            k=(j+a)%6
            # Full overlaps and the five bits remaining outside the center
            # appear in the same order to both satellites.
            for free in [False,True]:
                def view(j,a):
                    mask=m[(j+2*a)%6]
                    if free:mask&=~m[(j+3)%6]
                    return select(X[j],mask)
                q=view(j,a)
                assert q==view(k,-a) and len(q)==(5 if free else 42)
                assert set(q)==(set(X[j])&set(X[k]))-(set(G)if free else set())
    # Looking back from y on side j of x, the preceding and following
    # neighbors of x lie on sides h+1 and h-1 of y, where h=j+3.
    for j,(a,b) in enumerate(d):
        for delta in (-1,1):
            u,v=d[(j+delta)%6]
            assert (u-a,v-b)==d[(j+3-delta)%6]
    Path('physical.in').write_text(' '.join(map(str,m))+'\n',encoding='ascii')
def verify(name,reuse):
    assert sha('lower_certificate.json')=='a2f7e3b3ff8f73290f1fcc0e0649d7e563a4976536b987166eebb83034cd4002'
    cert=json.loads(Path(name).read_text())
    reserve=cert['reserve'];floor=cert['floor6'];prices=cert['prices']
    assert type(reserve)==type(floor)==int and 0<floor<=6*reserve and 7*reserve<=T
    assert prices and all(len(r)==5 and all(type(q)==int for q in r) and
                          all(0<=w<1<<54 for w in r[:4]) and 0<abs(r[4])<10**8 for r in prices)
    assert len({tuple(r[:4]) for r in prices})==len(prices)
    print('certificate',sha(name),'prices',len(prices),flush=True)
    geometry()
    if not reuse:
        import verify_lower
        assert verify_lower.check('lower_certificate.json')==F(31909511521,75948711300)
    else:print('using first-layer data from prior run',flush=True)
    assert sha('energy.bin')=='deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d'
    assert len(Path('core6750000_1.txt').read_text().splitlines())==2993
    # Independent check in physical coordinates that every all-low ring has a center in C.
    with open('physical.in','rb')as f:
        subprocess.run([str(Path('physical.exe').resolve())],stdin=f,check=True)
    with open('rebate.in','w',encoding='ascii')as f:
        print(floor,reserve,len(prices),file=f)
        for r in prices:print(*r,file=f)
    extra=cert.get('extra',[])
    assert len({p[0] for p in extra})==len(extra)
    with open('rebate_extra.in','w',encoding='ascii')as f:
        for w,s in extra:
            assert type(w)==type(s)==int and 0<w<1<<54 and L<=s<L+10**9
            print(w,s,file=f)
    print('additional active orbits',len(extra),flush=True)
    invocation=[str(Path('check_rebate.exe').resolve()),'rebate.in','rebate_extra.in']
    if '--two-parts' not in sys.argv:
        subprocess.run(invocation,check=True)
    else:
        N=2993+len(extra)
        jobs=[subprocess.Popen(invocation+[str(j)],stdout=subprocess.PIPE,text=True) for j in range(2)]
        counts=[0]*7;minimum=10**18
        results=[(job.communicate()[0],job.returncode) for job in jobs]
        for j,(log,code) in enumerate(results):
            print(log,end='')
            assert code==0
            row,=[s for s in log.splitlines() if s.startswith('SLICE ')]
            owner,n,done,contacts,paths,rings,refined,hi,sp,lo,b=map(int,row.split()[1:])
            assert owner==j and n==N and done==len(range(j,N,2)) and lo>=b==floor
            counts=[x+y for x,y in zip(counts,[done,contacts,paths,rings,refined,hi,sp])]
            minimum=min(minimum,lo)
        assert counts[0]==N
        print('centers %d legal contacts %d path checks %d compressed rings %d refinements %d'%tuple(counts[:5]))
        print('high senders refined %d special recipients refined %d'%tuple(counts[5:]))
        print('PASS min',minimum,'guaranteed',floor)
    bound=F(18,43)+(L+F(floor,6))/917809200
    assert str(bound)==cert['bound'] and bound>F(1157543987,2753427600)
    gap=F(53,126)-bound
    print('verified lower',bound,float(bound))
    print('gap to 53/126',gap,float(gap))
    return bound
if __name__=='__main__':
    args=[s for s in sys.argv[1:]if not s.startswith('--')]
    verify(args[0]if args else 'round3_certificate.json','--reuse-first'in sys.argv)

