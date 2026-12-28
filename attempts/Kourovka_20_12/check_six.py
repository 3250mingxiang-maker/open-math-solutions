"""Round 6. Exact grouped partner tests at the two cuts."""
if not __debug__:raise RuntimeError('assertions required')
from check_forks import Formula, F, inv, relator, clean, extend, certify, hashfile, tagged, T, D
from table_checks import evaluate,catalogue
from itertools import product,permutations,combinations
from collections import Counter
from pathlib import Path
import json
K=range(4); FOUR=(4,4,4)
DD=(0,1,2,3,4,5,11,12,13,14,15)
DT=(29,30,33,35,85,88,89,94,97,99,100,102,109)
ALL=DD+DT
def structure(i,steps,mode):
    assert i in ALL
    X,Y=pair=catalogue(FOUR)[i]
    if mode=='f94':
        from row_basis6 import row_basis
        assert i==94 and len(steps)==3 and all(type(x) is int and x in K for x in steps)
        a,j,k=steps
        A,B,C=data=row_basis(i)
        goal=B[3]+C[3]
        if a>=2:
            # Solve w from w (E_1 B C) = goal.
            w=clean(goal+inv(A[a][1:]+B[j]+C[k]))
            assert A[a][:1]==A[2]==bytes([F+4])
            A[2:]=[clean(w+d[1:]) for d in A[2:]]
        else:
            assert k<3
            C[3]=clean(inv(B[3])+A[a]+B[j]+C[k])
        assert clean(B[3]+C[3])==clean(A[a]+B[j]+C[k])
    elif mode=='s94':
        from row_basis6 import row_basis
        assert i==94 and len(steps)==3 and all(type(x) is int for x in steps)
        k,j,l=steps
        assert 0<=k<3 and j in K and l in K and j!=l
        A,B,C=data=row_basis(i)
        C[3]=clean(inv(B[l])+B[j]+C[k])
    elif mode in ('fixed','other'):
        from row_basis6 import row_basis
        assert not steps
        A,B,C=data=row_basis(i)
    else:A,B,C=data=evaluate(FOUR,pair,steps)
    if mode=='ends':
        assert i==102
        # T = {1,u^-1,u}; t = b3. Old p=t u^-1, old r=t.
        assert {x-F for x in data[1][1]}=={1} and data[1][3]==bytes([F+3])
        assert data[1][1]==bytes([F+1])
        p0,u0=bytes([F+1]),bytes([F+3])
        def rewrite(w):
            return clean(b''.join({F+1:p0+inv(u0),F-1:u0+inv(p0),F+3:p0,F-3:inv(p0)}.get(x,bytes([x])) for x in w))
        A,B,C=data=tuple(list(map(rewrite,L)) for L in data)
        assert C[1:3]==[inv(u0),u0]
    assert all(L[0]==b'' for L in data)
    p=Formula()
    for U in data:
        for x,y in combinations(U,2):p.emit(-p.eq(x,y))
    for U in (A,C):
        p.emit(*[-p.eq(x+y,y+x) for x,y in combinations(U[1:],2)])
    counts=Counter(clean(a+b+c) for a in A for b in B for c in C)
    for x,r in counts.items():
        if r==1:p.emit(*sorted({p.eq(x,y) for y in counts if y!=x}))
    for side,(U,V,W,chosen) in enumerate([(A,B,C,tagged(D,X)),([inv(x) for x in C],[inv(y) for y in B],[inv(z) for z in A],tagged(T if len(Y)==3 else D,Y))]):
        labels=[clean(a+b) for a,b in product(U,V)]
        loc=lambda t:labels[4*t[0]+t[1]]
        hit={}
        def partners(g):
            if g not in hit:
                hit[g]=[p.yes(sorted({-p.eq(g+z,x+t) for x,t in product(labels,W) if z!=t})) for z in W]
            return hit[g]
        for (h,j),(k,l) in chosen:
            g=loc((h,j))
            p.emit(p.eq(g,loc((k,l))))
            for r in K:
                if r not in (h,k):
                    for v in V:p.emit(-p.eq(g,U[r]+v))
            opts=partners(g)
            p.emit(*opts)
        if mode=='s94' and side==1:
            row,col,other=steps
            g=loc((row,col))
            assert g==loc((3,other))
            for r in range(3):
                if r!=row:
                    for v in V:p.emit(-p.eq(g,U[r]+v))
            p.emit(*partners(g))
        if mode not in ('s94','f94','twice','diagonal','spare','ends','fixed','other'):raise ValueError(mode)
        avoid=[[] for _ in K]
        repeated=set()
        for t,g in enumerate(labels):
            if g in repeated:continue
            repeated.add(g)
            # Use only the first occurrence of a label, allowing additional lifts.
            u=t//4
            more=sorted({p.eq(g,x) for x in labels[4*u+4:]})
            if not more:continue
            prev=sorted({-p.eq(g,x) for x in labels[:4*u]})
            end=p.any(more)
            for z in range(u+1,4):
                skip=sorted({-p.eq(g,x) for x in labels[4*z:4*z+4]})
                valid=p.yes([end,*prev,*skip])
                avoid[z].extend(p.yes([valid,a]) for a in partners(g))
            if u>0:
                valid=p.yes([end,*prev])
                for a in partners(g):
                    e=p.yes([valid,a])
                    for z in range(u):avoid[z].append(e)
        for L in avoid:p.twice(L)
        for h,k in combinations(K,2):
            for j,l in permutations(K,2):
                if ((h,j),(k,l)) not in chosen:
                    # Register the other prefix equalities for auxiliary joins.
                    p.eq(loc((h,j)),loc((k,l)))
        if mode in ('fixed','other','f94') and side==1:
            mark={loc(e[0]) for e in chosen}
            assert all(loc(x)==loc(y) for x,y in chosen)
            # A different active suffix needs a collision outside the marked cells.
            if mode!='f94':assert all(labels.count(x)==1 for x in labels if x not in mark)
            diff=[]
            if mode=='f94':
                for x in sorted(set(labels)-mark):
                    if labels.count(x)>1:diff.append(p.any(partners(x)))
            for x,y in combinations(sorted(set(labels)-mark),2):
                opts=partners(x)
                diff.append(p.yes([p.eq(x,y),p.any(opts)]))
            if mode=='other':p.emit(*diff)
            else:
                for t in diff:p.emit(-t)
                for e in chosen:p.twice(partners(loc(e[0])))
        if mode=='ends' and side==1:
            # Right gaps in the original orientation are left gaps here.
            ps=[]
            outs=[g+t for g in labels for t in W]
            for j in K:
                g=loc((3,j))
                for z,a in zip(W,partners(g)):
                    gaps=[p.yes(sorted({-p.eq(d+g+z,x) for x in outs})) for d in (u0,inv(u0))]
                    ps.append(p.yes([a,p.any(gaps)]))
            p.twice(ps)
        if mode=='spare' and side==1:
            assert i in (29,97,99,100,102)
            # Each retained suffix has exactly one lift in the first three
            # rows, the other at the last row. Count from that last row.
            sp=[]
            for j in K:
                g=loc((3,j))
                matches=[p.eq(g,x) for x in labels[:12]]
                has=p.any(matches)
                exact=p.yes([has,*[p.any([-u,-v]) for u,v in combinations(matches,2)]])
                sp.extend(p.yes([exact,h]) for h in partners(g))
            p.twice(sp)
    if mode=='diagonal':
        assert i in DD
        zones=[sorted({clean(A[j]+b+C[k]) for j in K for b in B for k in K
                       if (int(j>=2)+int(k>=2))%2==r}) for r in [0,1]]
        for x,y in product(*zones):p.emit(-p.eq(x,y))
    used=set()
    for x,y,z in combinations(sorted(counts),3):
        t=tuple(sorted((p.eq(x,y),p.eq(x,z),p.eq(y,z))))
        if 1 in t or t in used:continue
        used.add(t)
        a,b,c=t
        if a==b:p.emit(-a,c)
        elif b==c:p.emit(-b,a)
        else:p.tri(a,b,c)
    return p,data,len(counts)

def rebuild(i,record,mode):
    assert len(record) in (5,6)
    steps,n,m,units,joins=record[:5]
    p,data,nwords=structure(i,steps,mode)
    if len(record)==6:
        assert i in DD and mode=='diagonal' and not units
        p,stats=extend(p,i,record[:5],(0,nwords),[])
        for conflict in record[5]:check_elimination(p,data,conflict)
        return p,stats
    if mode in ('fixed','f94'):
        from check_forks import amenable_word
        p,stats=extend(p,i,[steps,n,m,[],joins],(1,nwords),data[1])
        assert len(set(units))==len(units)
        for h in units:
            assert type(h) is int and h in p.words
            w=p.words[h]
            assert w
            if not circle_reject(w,i):
                assert all(abs(x-F) in (1,2) for x in w) and amenable_word(w,{1,2})
            p.emit(-h)
        return p,(*stats[:-1],len(units))
    return extend(p,i,record,(int(i in DT),nwords),data[1] if i in DT else [])

def check_elimination(p,data,conflict):
    from check_forks import amenable_word
    if conflict[0]=='klein':
        from klein6 import obstruction
        _,eqs=conflict
        assert data[1]==[b'']+[bytes([F+k]) for k in (1,2,3)]
        assert all(abs(t-F)<=4 for w in data[0] for t in w)
        assert len(eqs)==len(set(eqs)) and all(type(h) is int and h in p.words and h!=1 for h in eqs)
        assert obstruction([p.words[h] for h in eqs])
        p.emit(*[-h for h in eqs])
        return
    rules,side,last=conflict
    assert type(side) is int and side in (0,1)
    assert type(last) is int and (last==0 or last in p.words)
    equations=[t for t,a in rules]+([last] if last else [])
    assert equations and all(type(t) is int and t in p.words and t!=1 for t in equations)
    assert len(equations)==len(set(equations))
    active=[p.words[t] for t in equations]
    factors=data[side]+data[side+1]
    for t,a in rules:
        assert type(a) is int and 1<=a<=5
        q=active.pop(0)
        letter=bytes([F+a])
        assert (q+inv(q)).count(letter)==1
        if letter not in q:q=inv(q)
        left,right=q.split(letter)
        value=inv(right+left)
        def subst(w):
            return clean(b''.join(value if x==F+a else inv(value) if x==F-a else bytes([x]) for x in w))
        active=[relator(subst(w)) for w in active]
        factors=list(map(subst,factors))
    gens={abs(t-F) for w in factors for t in w}
    if last:
        w,=active
        assert len(gens)==2 and amenable_word(w,gens)
    else:assert len(gens)<=1
    p.emit(*[-q for q in equations])

def circle_reject(w,i):
    """Independent pruning for the transfer test, with fixed opposite partner."""
    assert i in (30,33,35,94)
    # Check the orientation of each port explicitly. The row with colour
    # 0 is the identity. Cancel incident inverse steps including across the seam.
    code={1:1,2:2,5:3}
    seq=[]
    for a in w:
        if abs(a-F) not in code:return False
        t=code[abs(a-F)]
        seq.extend([t,0] if a>F else [0,t])
    sign=1
    while seq:
        k=next((k for k in range(len(seq)) if seq[k-1]==seq[k]),None)
        if k is None:break
        if k==0:
            seq=seq[1:-1]
            sign=-sign
        else:del seq[k-1:k+1]
    if not seq:return False
    if sign<0:seq=seq[-1:]+seq[:-1]
    n=len(seq)//2
    assert n and len(seq)==2*n
    L,Y=catalogue(FOUR)[i]
    cells=tagged(T,Y)
    avail=[[h for h in K if ''.join(L)[h] not in v] for v in Y]
    for cut in range(n):
        allowed={(j,q,h) for j in range(n) for q in range(3) for h in avail[q]
                 if j!=cut or str(seq[2*j]) not in T[q]}
        while allowed:
            erased=set()
            for j,q,h in allowed:
                for row,col in cells[q]:
                    if row==seq[2*j] and not any((seq[2*j+1],col) in e and
                           ((j+1)%n,r,h) in allowed for r,e in enumerate(cells)):
                        erased.add((j,q,h))
                    if row==seq[2*j-1] and not any((seq[2*j-2],col) in e and
                           ((j-1)%n,r,h) in allowed for r,e in enumerate(cells)):
                        erased.add((j,q,h))
            if not erased:break
            allowed-=erased
        if not allowed:return True
    return False

def verify(i,mode='twice',name=None,which=None):
    d=Path('.work')/('sixrun'+str(i));d.mkdir(exist_ok=True)
    b=Path('.work')/((name or mode)+'6-'+str(i)+'.json')
    payload=b.read_bytes()
    log=d/((name or mode)+'.log')
    if log.exists():
        import hashlib
        old=log.read_text(encoding='ascii').split()
        if len(old)==13 and old[-1]==hashlib.sha256(payload).hexdigest():
            print('Already collected',log,'Use audit_round6.py --replay for a fresh proof.',flush=True)
            return
    lock=log.with_suffix('.lock')
    try:lock.touch(exist_ok=False)
    except FileExistsError:
        print('Active verification in',d,flush=True)
        return
    try:
        s=certify(i,payload,mode,d,which or rebuild)
        print(s,flush=True)
        log.write_text(s+'\n',encoding='ascii')
    finally:lock.unlink()
if __name__=='__main__':
    import sys
    for i in map(int,sys.argv[2:]):verify(i,sys.argv[1])

