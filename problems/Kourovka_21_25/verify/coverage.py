"""Produce and check a partition into proved inequalities and remaining finite targets."""
from pathlib import Path
import json
from itertools import combinations_with_replacement
from small_profiles import fixed, factor
from rank_bounds import profiles, nonsub, calculate, count_bound, lines, moving, F, SCALE

def ceiling(x):
    return (x.numerator*SCALE+x.denominator-1)//x.denominator

def cutoff(n,h):
    return {(8,'S'):23,(9,'B'):19,(10,'S'):32,(10,'+'):29,(10,'-'):29,
            (11,'B'):32,(12,'S'):4,(12,'+'):5,(12,'-'):128,(13,'B'):5,
            (14,'S'):5,(14,'+'):4,(14,'-'):4,(15,'B'):5,(16,'-'):11,
            (20,'-'):4}.get((n,h),3)

def d12minus():
    n,h,q=12,'-',128
    ps=tuple(profiles(n,h))
    short=[p for p in ps if p[0]!=3]
    assert set(ps)-set(short)=={(3,1,1,6),(3,-1,1,6)}
    small=nonsub(n,h,q,short)[0][0]
    # For k=3 separate alternating and sporadic socles by their orders.
    u=F(3*count_bound(n,q,True),q**2)
    v=F(8*2*10**54*(count_bound(n,q)-count_bound(n,q,True)),q**30)
    y=lines(n,h,q,ps)
    z=moving(n,h,q,ps)
    return max(small,u+v)+y+z,((max(small,u+v),None),(F(0),None),y,z,len(ps))

def cases():
    tails,local,targets=[],[],[]
    for n in range(8,96):
        for h in (('B',) if n%2 else (('S',) if n==8 else ('S','+','-'))):
            first=2 if n>=48 and n%2==0 else cutoff(n,h)
            total,((x,_),(w,_),y,z,l)=d12minus() if (n,h)==(12,'-') else calculate(n,h,first)
            assert total<1,(n,h,first,total)
            tails.append([n,h,first,l,*(ceiling(a) for a in [x,w,y,z,total])])
            for q in range(3,first):
                if len(factor(q))!=1 or (h=='B' and q%2==0):continue
                tot,(xx,ww,yy,zz),rec=fixed(n,h,q)
                gap=1-yy-zz
                rows=list(combinations_with_replacement(sorted(rec,key=lambda b:b[2]),2))
                unresolved=[]
                for r,s in rows:
                    if gap<=0 or (r[0]+r[1])*(s[0]+s[1])>=gap**2:
                        unresolved.append([n,h,q,r[2],s[2]])
                if tot<1:assert not unresolved
                local.append([n,h,q,len(rec),len(rows),len(unresolved),ceiling(tot)])
                targets.extend(unresolved)
    return tails,local,targets

def audit():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    tails,local,targets=cases()
    # Check that the separate binary certificates and grid cover the initial fields.
    grid={}
    for line in Path('grid.jsonl').read_text().splitlines():
        row=json.loads(line)
        group,n,q=row['spec']
        h={ 'D+':'+','D-':'-','B':'B','S':'S' }.get(group)
        if h:
            grid[n,h,q]={tuple(c['primes']) for c in row['certified']}
    binary={}
    for filename in ['large.jsonl','orthogonal.jsonl','rank7_binary.jsonl']:
        for line in Path(filename).read_text().splitlines():
            c=json.loads(line)
            if filename=='large.jsonl':
                m,r,_,s=c[:4]
                h='S'
            else:
                m,b,r,_,s=c[:5]
                h='+-'[b]
            binary.setdefault((2*m,h,2),set()).add((r,s))
    from small_profiles import profiles_q
    def ordered(n,h,q):
        return set(combinations_with_replacement(sorted(p[4] for p in profiles_q(n,h,q)),2))
    nbin=0
    for n,h,q,*_ in tails:
        if n%2==0 and q>2:
            found=grid.get((n,h,2),binary.get((n,h,2),set()))
            expected=ordered(n,h,2)
            assert expected<=found,(n,h,expected-found)
            nbin+=len(expected)
    todo=[c for c in targets if tuple(c[3:]) not in grid.get(tuple(c[:3]),set())]
    checked=sum(row[4] for row in local)
    print('Dimension and family rows:',len(tails),'block profiles:',sum(t[3] for t in tails))
    print('Worst tail (n, family, q0, profiles, ordinary, exceptional, lines, moving, total in millionths):',
          max(tails,key=lambda t:t[-1]))
    print('Binary overlap covered by orbit or word certificates:',nbin)
    print('Local groups:',len(local),'prime pairs:',checked,'by inequalities:',checked-len(targets),
          'by old grid:',len(targets)-len(todo),'new matrix targets:',len(todo))
    from collections import Counter
    print('New targets by dimension and family:',sorted(Counter(tuple(c[:2]) for c in todo).items()))
    print('New targets by model:',len(set(tuple(c[:3]) for c in todo)))
    assert len({tuple(c) for c in todo})==len(todo)
    return dict(tails=tails,local=local,targets=todo)

if __name__=='__main__':
    import sys
    data=audit()
    fn=Path('coverage.json')
    if sys.argv[1:]==['write']:
        fn.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:
        assert not sys.argv[1:] and data==json.loads(fn.read_text())
        print('Exact partition matches coverage.json.')
