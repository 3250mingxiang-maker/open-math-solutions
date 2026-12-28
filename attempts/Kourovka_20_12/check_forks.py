"""Round 5 certificate kernel. Only stdlib Python and the prior word routines.

Construct a fresh propositional instance from the pinned catalog, reconstruct
all forks on the original grid and check every auxiliary relator. No dependency
on the discovery program or PySAT. Run from the attempt directory.
"""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
import json,sys,os,subprocess,lzma,hashlib
from functools import lru_cache
from itertools import permutations,combinations,product
from collections import Counter
from table_checks import catalogue,evaluate
from prior_audit import F,inv,clean,relator,conjugates
from mark_audit import D,T,key
from bridge_check import rotate
from audit_round4 import intervals

M=(3,5,4)
R=range(3);J=range(5);K=range(4)
def previous():
    keys,=[L.split()[2] for L in Path('round4-audit.log').read_text().splitlines() if L.startswith('REMAINING 354 ')]
    out=set()
    for b in keys.split(','):
        p=b.split('-');out.update(range(int(p[0]),int(p[-1])+1))
    assert intervals(out)==keys and len(out)==33
    return frozenset(out)

def tagged(rows,words):
    return tuple(tuple(zip(map(int,r),map(int,s),strict=True)) for r,s in zip(rows,words,strict=True))
def support(e):return tuple(i for i,j in e)
@lru_cache(None)
def prefix_grids():
    allgrids=set()
    for row,kind,*_ in json.loads(Path('five-grids.json').read_bytes()):
        if kind!='forest':continue
        for r,j in product(permutations(R),permutations(J)):
            def perm(s):
                return tuple(sorted((r[int(a)],j[int(b)]) for a,b in zip(s[::2],s[1::2],strict=True)))
            allgrids.add(frozenset(map(perm,row.split())))
    return allgrids

@lru_cache(None)
def possible(L,left):
    ans=set()
    for i in left:
        x,y=catalogue(M)[i]
        assert len(y)==2
        for f in permutations('01234'):
            sub=str.maketrans('01234',''.join(f))
            if key(T,tuple(q.translate(sub) for q in x))==L:
                for b in permutations(K):
                    es=[]
                    for h,(u,v) in enumerate(y):
                        es.append(tuple(sorted(((b[2*h],int(f[int(u)])),(b[2*h+1],int(f[int(v)]))))))
                    ans.add(tuple(sorted(es)))
    return sorted(ans)

def amenable_word(w,letters):
    # Independent elementary Nielsen reduction, returning only a sufficient test.
    assert w and len(letters)==2 and all(abs(x-F) in letters for x in w)
    @lru_cache(None)
    def check(v):
        if not v:return False
        if len(v)<=4:return True
        for l in letters:
            a,b=bytes([F+l]),bytes([F-l])
            if v.count(a)+v.count(b)==1:return True
            if v.count(a)==v.count(b)==1 and any((u[:1],u[2:3]) in ((a,b),(b,a)) for u in conjugates(v)):return True
            z,=letters-{l}
            for c in [bytes([F+z]),bytes([F-z])]:
                for y in (a+c,c+a):
                    h=relator(v.replace(a,y).replace(b,inv(y)))
                    if len(h)<len(v) and check(h):return True
        return False
    return check(w)

class Formula:
    def __init__(self):
        self.count=0;self.rows=[];self.id={};self.words={}
        self.emit(self.eq(b'',b''))
    def fresh(self):
        self.count+=1
        return self.count
    def eq(self,a,b):
        w=relator(inv(b)+a)
        if w not in self.id:
            i=self.id[w]=self.fresh()
            self.words[i]=w
        return self.id[w]
    def emit(self,*cl):
        self.rows.append(cl)
    def yes(self,terms):
        lits=list(terms);i=self.fresh()
        self.rows.extend((-i,t) for t in lits)
        self.emit(i,*[-t for t in lits])
        return i
    def any(self,terms):return -self.yes(-t for t in terms)
    def twice(self,L):
        for j in range(len(L)):self.emit(*(L[:j]+L[j+1:]))
        self.emit(*L)
    def tri(self,a,b,c):
        self.emit(-a,-b,c);self.emit(-a,-c,b);self.emit(-b,-c,a)
    def build(self,n,data,remaining,exact_active=False):
        A,B,C=data
        def grid(U,V,W):
            return [(a+b+c,k) for a in U for b in V for k,c in enumerate(W)]
        def coin(U,V,e):
            return [U[i]+V[j] for i,j in e]
        def conflicts(U,V,W,k,t):
            return {self.eq(t,q) for q,j in grid(U,V,W) if j!=k}
        def candidates(n):
            return [((i,j),(k,h)) for i in range(n) for k in range(i+1,n) for j in J for h in J if j!=h]
        L0,D0=catalogue(M)[n]
        L=tagged(T,L0);K0=tagged(D,D0)
        assert n in remaining
        MATCH=possible(L0,remaining)
        assert K0 in MATCH
        if exact_active:
            # Every possible triangle uses exactly the complement of the
            # common column of the two fixed matching edges.
            shared=set(D0[0])&set(D0[1])
            assert len(shared)==1 and set(''.join(L0))==set('01234')-shared
            for i in remaining:
                X,Y=catalogue(M)[i]
                assert len(Y)==2 and len(set(Y[0])&set(Y[1]))==1
                assert set(''.join(X))==set('01234')-(set(Y[0])&set(Y[1]))
            for E in prefix_grids():
                if E.issuperset(L):
                    assert all(any(str(j) in shared for i,j in e) for e in E.difference(L))
        eligible=set(sum(MATCH,()))
        collisions={}; partners={}; live={}
        for S in data:
            for a,b in combinations(S,2):self.emit(-self.eq(a,b))
        for S in (A,C):
            self.emit(*[-self.eq(x+y,y+x) for x,y in combinations(S[1:],2)])
        outputs=Counter(clean(g) for g,k in grid(A,B,C))
        for g in outputs:
            if outputs[g]==1:self.emit(*sorted({self.eq(g,q) for q in outputs if g!=q}))
        for rev in (False,True):
            U,V,W=([inv(c) for c in C],[inv(b) for b in B],[inv(a) for a in A]) if rev else (A,B,C)
            cache={}
            def unique(e,k):
                i,j=e[0]
                if (i,j,k) not in cache:
                    opts=conflicts(U,V,W,k,U[i]+V[j]+W[k])
                    cache[i,j,k]=self.yes(sorted(-x for x in opts))
                return cache[i,j,k]
            def extra(e):
                p=coin(U,V,e)[0]
                return [-self.eq(p,q+v) for t,q in enumerate(U) if t not in support(e) for v in V]
            for e in candidates(len(U)):
                flag=collisions[rev,e]=self.eq(*coin(U,V,e))
                if rev and e in eligible:
                    exact=self.yes([flag]+extra(e))
                    partners[e]=[self.yes([exact,unique(e,k)]) for k in R]
                    live[e]=self.any(partners[e])
            for e in (K0 if rev else L):
                self.emit(collisions[rev,e])
                for t in extra(e):self.emit(t)
                self.emit(*(unique(e,k) for k in range(len(W))))
        choices=[s for s in prefix_grids() if s.issuperset(L)]
        assert choices and all(3<=len(s)<=4 for s in choices)
        all_edges=sorted(frozenset().union(*choices))
        for e in candidates(3):
            if e not in all_edges:self.emit(-collisions[False,e])
        added=[collisions[False,e] for e in all_edges if e not in L]
        for x,y in combinations(added,2):self.emit(-x,-y)
        if frozenset(L) not in choices:self.emit(*added)
        for u in ((0,1),(0,2),(1,2)):
            places=[]
            for e in all_edges:
                if support(e)==u:
                    for k in K:
                        t=coin(A,B,e)[0]+C[k]
                        places.append(self.yes([collisions[False,e]]+[-i for i in sorted(conflicts(A,B,C,k,t))]))
                        if exact_active and e not in L:self.emit(-places[-1])
            self.twice(places)
        for e in K0:
            alt=self.any(self.yes([live[f],live[g]]) for f,g in MATCH if e not in (f,g))
            self.emit(*partners[e])
            for k in R:self.emit(alt,*(x for j,x in enumerate(partners[e]) if j!=k))
        for e,h in combinations(sorted(live),2):
            if len(set(support(e)+support(h)))==4 and (e,h) not in MATCH:self.emit(-live[e],-live[h])
        done=set()
        for x,y,z in combinations(sorted(outputs),3):
            a,b,c=sorted([self.eq(x,y),self.eq(y,z),self.eq(x,z)])
            if a==1 or (a,b,c) in done:continue
            done.add((a,b,c))
            if a==b:self.emit(-a,c)
            elif b==c:self.emit(-b,a)
            else:self.tri(a,b,c)
        return len(choices),len(MATCH)

def transfer_reject(w,L):
    """A corner of every claimed closed walk must be avoidable."""
    if not w or not all(abs(t-F) in (1,2) for t in w):return False
    s=[]
    for t in w:
        x=t-F
        pair=(x,0) if x>0 else (0,-x)
        for a in pair:
            if s and s[-1]==a:s.pop()
            else:s.append(a)
    assert len(s)%2==0
    n=len(s)//2
    if not n:return False
    marks=tagged(T,L)
    def requirements(site,e):
        for row,column in e:
            for off,step in ((2*site,1),(2*site-1,-1)):
                if s[off]==row:
                    dest=(site+step)%n
                    cell=(s[off+step],column)
                    yield dest,next((f for f in marks if cell in f),None)
    # Compute the implication closure of each possible starting occupancy.
    # A start survives a cut if the whole closure avoids its forbidden port.
    survives=set()
    for seed in product(range(n),marks):
        seen=set()
        todo=[seed]
        while todo:
            i,e=todo.pop()
            if e is None:break
            if (i,e) in seen:continue
            seen.add((i,e))
            todo.extend(requirements(i,e))
        else:
            survives.update(set(range(n))-{i for i,e in seen if s[2*i] in support(e)})
    return len(survives)<n

def reconstruct(index,record,remaining):
    steps,n,m,units,joins=record
    pair=catalogue(M)[index]
    path=bool(steps and steps[0]=='path')
    use_girth=bool(steps and steps[0] in ('girth','path'))
    if steps and steps[0] in ('tree','girth','path'):
        _,base,shift=steps[:3]
        assert len(steps)==3 or (path and len(steps)==4)
        assert type(base) is int and base in K and type(shift) is int and shift in J
        L,Y=pair
        assert set(''.join(L))==set('0123') and len(Y)==2
        A=[b'',bytes([F+1]),bytes([F+2])]
        B={base:b''}
        for _ in range(3):
            i,j,k,l=next((i,j,k,l) for e in tagged(T,L) for (i,j),(k,l) in (e,e[::-1]) if j in B and l not in B)
            B[l]=clean(inv(A[k])+A[i]+B[j])
        assert all(clean(A[i]+B[j])==clean(A[k]+B[l]) for ((i,j),(k,l)) in tagged(T,L))
        B[4]=B.get(shift,b'')+bytes([F+3])
        C=[b'',None,bytes([F+4]),None]
        for (i,j),(k,l) in tagged(D,Y):C[k]=clean(inv(B[l])+B[j]+C[i])
        data=(A,[B[t] for t in J],C)
    else:data=evaluate(M,pair,steps)
    assert data
    proof=Formula()
    stats=proof.build(index,data,remaining,exact_active=path)
    out,stats=extend(proof,index,record,stats,data[0],girth=use_girth,transfer=pair[0] if path else None)
    if path and len(steps)==4:
        assert index==64
        for pivots,target in steps[3]:
            assert len(pivots) in (1,2) and type(target) is int
            assert all(type(i) is int and i in proof.words and i<=n for i in [target]+[i for i,_ in pivots])
            substitutions=[]
            def subst(r):
                for b,y in substitutions:
                    r=relator(r.replace(b,y).replace(inv(b),inv(y)))
                return r
            for i,j in pivots:
                assert type(j) is int and j in (3,4)
                r=subst(proof.words[i])
                b=bytes([F+j])
                assert (r+inv(r)).count(b)==1
                p,=[u for u in conjugates(r) if u.startswith(b)]
                substitutions.append((b,inv(p[1:])))
            w=subst(proof.words[target])
            assert w and all(abs(u-F) in (1,2) for u in w)
            assert transfer_reject(w,pair[0]) or amenable_word(w,{1,2})
            proof.emit(*[-i for i,_ in pivots],-target)
    return out,stats

def extend(proof,index,record,stats,A,girth=False,transfer=None):
    _,n,m,units,joins=record
    assert (proof.count,len(proof.rows))==(n,m),(index,proof.count,len(proof.rows),n,m)
    variables=list(proof.words)
    assert variables[0]==1
    for i,h,j,k,z in joins:
        assert all(type(q) is int for q in (i,h,j,k,z)) and 0<i<len(variables) and 0<j<len(variables)
        a,b=variables[i],variables[j]
        v=relator(rotate(proof.words[a],h)+inv(rotate(proof.words[b],k)))
        assert v and 0<z<=len(variables)
        if z==len(variables):
            assert v not in proof.id
            variables.append(proof.eq(v,b''))
        d=variables[z]
        assert proof.words[d]==v
        proof.tri(a,b,d)
    letters={abs(x-F) for w in A for x in w}
    assert (not units or len(letters)==2) and len(set(units))==len(units)
    extra=set()
    if girth:
        from short5 import excluded
        extra=excluded(tuple(A))
        assert b'' not in extra
    for t in units:
        assert type(t) is int and t in proof.words
        assert proof.words[t] in extra or (transfer and transfer_reject(proof.words[t],transfer)) or amenable_word(proof.words[t],letters)
        proof.emit(-t)
    return proof,(*stats,n,m,len(joins),len(units))

def emit_dimacs(f,p):
    buf=['p cnf %d %d'%(p.count,len(p.rows))]
    buf.extend(' '.join(map(str,cl))+' 0' for cl in p.rows)
    f.write_bytes(('\n'.join(buf)+'\n').encode('ascii'))
def hashfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def certify(index,payload,remaining,folder,builder=reconstruct):
    f=folder/'formula.cnf';lrat=folder/'proof.lrat'
    proof,stats=builder(index,json.loads(payload),remaining)
    emit_dimacs(f,proof)
    lrat.write_bytes(b'')
    s=subprocess.run(['cadical','--lrat','--no-binary',f,lrat],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert s.returncode==20 and b's UNSATISFIABLE' in s.stdout.splitlines(),s.stdout[-500:]
    verifier=Path('.work')/('check_rup.exe' if os.name=='nt' else 'check_rup')
    ver=subprocess.check_output([verifier.resolve(),f,lrat],text=True).split()
    assert ver[:6]==['PASS','RUP',str(proof.count),'variables',str(len(proof.rows)),'clauses'] and ver[7:]==['hints'] and int(ver[6])>0
    return ' '.join(map(str,['PASS',index,*stats,proof.count,len(proof.rows),int(ver[6]),hashfile(f),hashlib.sha256(payload).hexdigest()]))

def run():
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--collect',nargs='+',type=int)
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--stem',default='fork5')
    ap.add_argument('--input',default='try5')
    ap.add_argument('--removed',nargs='*',type=int,default=[])
    args=ap.parse_args()
    folder=Path('.work')/args.stem
    folder.mkdir(exist_ok=True)
    remaining=previous()-set(args.removed)
    out=Path(args.stem+'.log')
    bank=Path(args.stem+'.xz')
    if args.collect:
        records={}
        for i in args.collect:
            p=Path('.work')/(args.input+'-'+str(i)+'.json')
            records[str(i)]=json.loads(p.read_bytes())
        assert len(records)==len(args.collect)
        raw=json.dumps([sorted(remaining),records],separators=(',',':')).encode('ascii')
        bank.write_bytes(lzma.compress(raw,preset=4))
        expected=None
    else:
        left,records=json.loads(lzma.decompress(bank.read_bytes()))
        if args.removed:assert sorted(remaining)==left
        assert left==sorted(set(left)) and set(left)<=previous()
        remaining=frozenset(left)
        expected=out.read_text(encoding='ascii').splitlines()
    assert records and set(map(int,records))<=remaining
    if args.ids:assert not args.collect and set(args.ids)<=set(map(int,records))
    with (out if args.collect else folder/'repeat.log').open('w',encoding='ascii',newline='\n',buffering=1) as fh:
        for idx,record in records.items():
            i=int(idx)
            if args.ids and i not in args.ids:continue
            payload=json.dumps(record,separators=(',',':')).encode('ascii')
            line=certify(i,payload,remaining,folder)
            if expected is not None:assert line in expected
            print(line,file=fh)
            print(line,flush=True)
    print('PASS',bank,hashfile(bank),flush=True)
if __name__=='__main__':run()

