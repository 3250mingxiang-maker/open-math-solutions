"""Round 6 coverage and certificate replay. No discovery modules or PySAT needed."""
if not __debug__:raise RuntimeError('assertions required')
import sys,os,re,json,lzma,subprocess,hashlib,argparse
from collections import Counter
from itertools import product,combinations
from pathlib import Path
from copy import deepcopy
from audit_round4 import read,digest,intervals
from check_six import DD,DT,ALL,T,D,K,FOUR,structure,rebuild,catalogue,tagged,F,inv,clean,relator,certify,hashfile,circle_reject
from check_forks import amenable_word,emit_dimacs
from row_basis6 import row_basis
from chars6 import build as modular
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
TEMP=Path('.work/audit6')
TEMP.mkdir(parents=True,exist_ok=True)
SPARE=(29,97,99,100)
FORK=(30,33,35)
DIRECT=(85,88,89,109)
DIAGS=(0, 1, 2, 3, 4, 5, 11, 12, 14, 15)

def arithmetic(native):
    # All code uses the pinned DD fields, with middle indices in row order.
    fields=''.join(' '.join([str(i),*sum(catalogue(FOUR)[i],())])+'\n' for i in DD)
    q=read('quotients6.log')
    counters=read('characters6.log')
    rows=lzma.decompress(Path('characters6.xz').read_bytes()).decode('ascii').splitlines()
    kept=read('characters6.txt')
    if native:
        ext='.exe' if os.name=='nt' else ''
        def rerun(stem):
            r=subprocess.run([str(Path('.work',stem+ext).resolve())],text=True,input=fields,
                             capture_output=True,check=True)
            return r.stdout.splitlines(),r.stderr.splitlines()
        assert rerun('quotients6')==(q,[])
        assert rerun('characters6')==(rows,counters)
    assert len(q)==len(DD)
    for i,line in zip(DD,q,strict=True):
        h=line.split()
        assert h[:2]==['PASS',str(i)] and h[2::2][:3]==['order','prime','nodes'] and len(h)==12
        assert 0<int(h[3])<=120 and 1<=int(h[5])<=43 and h[7]=='1'
    assert sum(int(t.split()[-1]) for t in q)==14906994
    primes=[p for p in range(19,44) if all(p%d for d in range(2,p))]
    keys=list(product(DD,reversed(primes)))
    counts=Counter()
    for l in rows:
        i,p,*v=map(int,l.split())
        assert (i,p) in keys and len(v)==5 and all(0<=x<p for x in v) and next(x for x in v if x)==1
        counts[i,p]+=1
    assert len(set(rows))==len(rows)==164032 and len(keys)==len(counters)
    total=0
    for (i,p),l in zip(keys,counters,strict=True):
        n=sum(p**d for d in range(5))
        assert l==f'PASS {i} {p} {n} {counts[i,p]}'
        total+=n
    assert total==114837745
    from sieve6 import filter_rows
    assert filter_rows(rows)==kept and len(kept)==7986
    assert Counter(int(t.split()[1]) for t in kept)=={19:5887,23:1676,29:391,31:32}
    print('PASS abelian quotients, 14906994 terminal visits, order <= 120, preliminary primes <= 43',digest(q))
    print('PASS characters',total,'projective vectors,',len(rows),'retained',digest(rows),digest(counters))
    print('PASS bit-parallel unit propagation',len(kept),'remaining',digest(kept))

def validate_sources(args):
    ref=Path('../../datasets/formal-conjectures/FormalConjectures/Kourovka/20_12.lean')
    assert read(ref)==read('original.lean')
    def definition(path):
        s='\n'.join(read(path))
        return s[s.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert definition('original.lean')==definition('partial.lean')
    print('PASS reference and ordered definition',digest(read(ref)))
    src=read('escape6.lean')+read('diameter6.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b','\n'.join(src))
    names=[t.split()[2] for t in src if t.startswith('#print axioms ')]
    lines=read('round6-axioms.log')
    assert len(names)==len(set(names))==22 and len(lines)==22
    for n,line in zip(names,lines,strict=True):
        axioms='propext' if n in ('conj_ratio_sign','diagonal_square') else 'propext, Classical.choice, Quot.sound'
        assert line=="'Kourovka.«20.12»."+n+"' depends on axioms: ["+axioms+']'
    if args.build_logs:assert read('.work/triad/escape6.log')+read('.work/triad/diameter6.log')==lines
    print('PASS 22 axiom lists',digest(lines),'Lean source',digest(src))
    if args.prior:
        r=subprocess.run([sys.executable,'-B','audit_round5.py'],stdout=subprocess.PIPE,check=True)
        assert r.stdout.decode('utf8').splitlines()==read('round5-audit.log')
    prev=read('round5-audit.log')
    assert 'REMAINING 444 '+intervals(ALL) in prev and 'REMAINING 354 none' in prev
    assert all(len(catalogue(FOUR)[i][1])==(3 if i in DT else 2) for i in ALL)
    print('PASS prior ledger',digest(prev),'444',intervals(ALL))

def triangle_geometry():
    for i in SPARE:
        _,Y=catalogue(FOUR)[i]
        cells=tagged(T,Y)
        assert len(set(sum(cells,())))==6
        labels=[set.intersection(*(set(map(int,e)) for t,e in zip(T,Y) if str(j) in t)) for j in range(3)]
        assert all(len(q)==1 for q in labels)
        a=[next(iter(q)) for q in labels]
        assert len(set(a))==3
        bases=set(range(3))
        for (u,j),(v,k) in cells:
            assert {j,k}=={a[u],a[v]}
            if j==a[u]:bases-={u,v}
        assert bases
    for i in (*FORK,94):
        A,B,C=row_basis(i)
        X,Y=catalogue(FOUR)[i]
        assert A[0]==B[0]==C[0]==b'' and C[1:]==[b'e',b'd',b'a'] and A[2]==b'j'
        assert {abs(t-F) for w in B for t in w}=={1,2}
        reached={0}
        for _ in K:
            for (u,j),(v,k) in tagged(T,Y):
                if j in reached or k in reached:reached.update([j,k])
                assert clean(B[j]+C[u])==clean(B[k]+C[v])
        assert reached==set(K)
        for (u,j),(v,k) in tagged(D,X):assert clean(A[u]+B[j])==clean(A[v]+B[k])
    print('PASS crossed triangles',intervals(SPARE),'row coordinates',intervals((*FORK,94)))

def n94():
    # Independent coverage of every extra active suffix.
    A,B,C=row_basis(94)
    marks=tagged(T,catalogue(FOUR)[94][1])
    free=sorted(set(product(range(3),K))-set(sum(marks,())))
    assert len(free)==6
    for (a,j),(b,k) in combinations(free,2):
        assert amenable_word(relator(B[j]+C[a]+inv(B[k]+C[b])),{1,2})
    extra=['%d%d%d'%(a,j,k) for a,j in free for k in K if j!=k]
    assert len(extra)==18
    print('PASS 94 extra suffixes, 15 impossible triangle pairs and 18 spare lifts')
    # The seven alternative cells in the same small spare block are impossible.
    goal=B[3]+C[3]
    other={}
    for a,j,k in product(K,repeat=3):
        t=clean(A[a]+B[j]+C[k])
        if (a,j,k)==(0,3,3):continue
        assert t!=goal
        if a<2 and k==3:
            assert amenable_word(relator(t+inv(goal)),{1,2})
        else:other.setdefault(t,'%d%d%d'%(a,j,k))
    assert len(other)==37
    print('PASS 94 fixed, 63 alternative positions, seven local exclusions, 37 remaining words')
    return extra,sorted(other.values())

def plan():
    assert set(DIRECT+SPARE+FORK+(102,94))==set(DT)
    assert set(DIAGS)<=set(DD)
    systems=[('twice',i,'') for i in DIRECT]+[('spare',i,'') for i in SPARE]+[('ends',102,'')]
    for i in FORK:systems.extend([('other',i,''),('fixed',i,'')])
    extra,fixed=n94()
    systems.extend(('s94',94,j) for j in extra)
    systems.extend(('f94',94,j) for j in fixed)
    systems.extend(('diagonal',i,'') for i in DIAGS)
    systems.extend(('prime',i,'') for i in DD)
    assert len(set(systems))==len(systems)
    return systems

def key(t):return '-'.join(str(x) for x in t if x!='')
def paths(t):
    mode,i,j=t
    w=Path('.work')
    if mode=='s94':return w/('s94-'+j+'.json'),w/'run94'/(j+'.log')
    if mode=='f94':return w/'f94'/(j+'.json'),w/'f94'/(j+'.log')
    if mode=='prime':return w/'chrall'/(str(i)+'.json'),w/'chrall'/(str(i)+'.log')
    return w/(mode+'6-'+str(i)+'.json'),w/('sixrun'+str(i))/(mode+'.log')
def payload(record):return json.dumps(record,separators=(',',':')).encode('ascii')
def collect(systems):
    archive={};lines=[]
    for t in systems:
        first,second=paths(t)
        r=json.loads(first.read_bytes())
        line,=read(second)
        assert hashlib.sha256(payload(r)).hexdigest()==line.split()[-1]
        archive[key(t)]=r
        lines.append(key(t)+' '+line)
    Path('round6.xz').write_bytes(lzma.compress(payload(archive),preset=1))
    Path('round6.log').write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
def reject(fn):
    try:fn()
    except AssertionError:return
    raise AssertionError('malformed input accepted')
def negative(records):
    i=DIRECT[0]
    r=deepcopy(records['twice-'+str(i)])
    assert r[4]
    r[4][0][1]=-1
    reject(lambda:rebuild(i,r,'twice'))
    r=deepcopy(records['twice-'+str(i)])
    r[3]=[1]
    reject(lambda:rebuild(i,r,'twice'))
    reject(lambda:structure(94,[0,3,3],'f94'))
    reject(lambda:structure(94,[1,2,2],'s94'))
    reject(lambda:structure(16,[],'twice'))
    witness=deepcopy(records['diagonal-0'])
    assert witness[5] and witness[5][0][0]=='klein'
    witness[5][0][1]=witness[5][0][1][:1]
    reject(lambda:rebuild(0,witness,'diagonal'))
    print('PASS rejected invalid rotation, trivial unit, two illegal branches, out-of-scope index and truncated Klein witness')
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('--replay',action='store_true')
    ap.add_argument('--collect',action='store_true')
    ap.add_argument('--build-logs',action='store_true')
    ap.add_argument('--prior',action='store_true')
    ap.add_argument('--native',action='store_true',help='rerun the two C++ enumerations')
    ap.add_argument('--also-replay',nargs='+',default=[])
    args=ap.parse_args()
    validate_sources(args)
    triangle_geometry()
    from strip6 import audit
    audit()
    import io,contextlib,rank6
    with contextlib.redirect_stdout(io.StringIO()) as batch:
        rank6.audit()
    lines=batch.getvalue().splitlines()
    assert lines==read('rank6.log')
    print(lines[-1],digest(lines))
    arithmetic(args.native or args.replay)
    systems=plan()
    if args.collect:collect(systems)
    archive=json.loads(lzma.decompress(Path('round6.xz').read_bytes()))
    lines=read('round6.log')
    assert list(archive)==list(map(key,systems)) and len(lines)==len(systems)
    assert not (set(DD)&set(DT)) and set(ALL)==set(DD)|set(DT)
    assert set(args.also_replay)<=set(archive)
    counts={}
    other_units=0
    for t,s in zip(systems,lines,strict=True):
        mode,i,j=t
        code,line=s.split(' ',1)
        assert code==key(t)
        record=archive[code]
        if j:assert record[0]==list(map(int,j))
        fields=line.split()
        assert fields[0:2]==['PASS',str(i)] and len(fields)==13
        meta=list(map(int,fields[2:11]))
        block=payload(record)
        assert hashlib.sha256(block).hexdigest()==fields[-1] and meta[-1]>0
        builder=modular if mode=='prime' else rebuild
        p,stats=builder(i,record,mode)
        assert [*stats,p.count,len(p.rows)]==meta[:-1],code
        if mode=='ends':
            _,(_,B,C),_=structure(i,record[0],mode)
            assert B==[b'',b'gc',b'gii',b'g'] and C==[b'',b'c',b'i',b'a']
        if mode in ('fixed','f94'):
            for t in record[3]:
                w=p.words[t]
                if not (all(abs(x-F)<=2 for x in w) and amenable_word(w,{1,2})):
                    assert circle_reject(w,i)
                    other_units+=1
        f=TEMP/'formula.cnf'
        emit_dimacs(f,p)
        assert hashfile(f)==fields[-2],code
        if args.replay or code in args.also_replay:
            assert certify(i,block,mode,TEMP,builder)==line
        counts.setdefault(mode,Counter()).update(systems=1,joins=meta[4],units=meta[5],
            clauses=meta[7],hints=meta[8],conflicts=(len(record[5]) if len(record)>5 else 0))
    total=Counter()
    for mode,c in counts.items():
        print('PASS',mode,dict(c),flush=True)
        total.update(c)
    print('PASS transfer units beyond the elementary test',other_units)
    print('PASS bank',hashfile(Path('round6.xz')),'ledger',digest(lines))
    negative(archive)
    print('PASS TOTAL',dict(total))
    print('PASS 444 removed',intervals(DT),'diagonal only',intervals(DIAGS))
    print('PASS all 11 matching cases, no prime divisor greater than 17 in the normalized abelianization')
    print('REMAINING 444',intervals(DD))
    print('PASS all group witnesses and formula digests. Use --replay to regenerate LRAT.')
if __name__=='__main__':run()
