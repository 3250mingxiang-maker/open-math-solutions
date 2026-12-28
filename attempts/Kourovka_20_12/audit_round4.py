"""Coverage audit, with an optional complete refutation replay.

Run in the attempt directory, with assertions. This does not treat the
one-line summaries as proof traces. The --replay switch regenerates each
successful group witness, reconstructs the CNF and checks a fresh LRAT.
"""
if not __debug__:raise RuntimeError('assertions required')
import os, sys, re, json, subprocess
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import groupby
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ.update(PYTHONUTF8='1',PYTHONHASHSEED='0')
def read(s):return Path(s).read_text(encoding='utf-8-sig').splitlines()
def digest(lines):return sha256(('\n'.join(lines)+'\n').encode('utf8')).hexdigest()
def intervals(xs):
    blocks=[]
    for _,g in groupby(enumerate(sorted(xs)),key=lambda t:t[1]-t[0]):
        values=[i for n,i in g]
        blocks.append(str(values[0])+('-'+str(values[-1]) if len(values)>1 else ''))
    return ','.join(blocks)
def previous(tag):
    s,=[t.split()[2] for t in read('continuation-audit.log') if t.startswith('REMAINING '+tag+' ')]
    ids=set()
    for r in s.split(','):
        d=list(map(int,r.split('-')))
        ids.update(range(d[0],d[-1]+1))
    assert intervals(ids)==s and len(ids)=={'354':370,'444':53}[tag]
    return ids
def replay_log(script,record):
    run=subprocess.run([sys.executable,'-B',script],stdout=subprocess.PIPE,check=True)
    lines=run.stdout.decode('utf-8-sig').splitlines()
    assert lines==read(record),(record,lines[-2:])
    print('PASS regenerated',script,len(lines),'lines',digest(lines),flush=True)
def lean_lines():
    logs=[]
    for name,cnt in [('paired_columns',6),('support_overlap',2),('forest_growth',3),('touched_growth',5)]:
        src=ROOT/'.work'/'triad'/(name+'.lean') if name=='support_overlap' else Path(name+'.lean')
        lines=read(ROOT/'.work'/'triad'/(name+'.log'))
        assert not any('error:' in t for t in lines)
        logs.extend([name+' '+digest(read(src)),*(t for t in lines if 'axioms' in t)])
    return logs
def verify_lean():
    lines=read('round4-axioms.log')
    at=0
    for name,cnt in [('paired_columns',6),('support_overlap',2),('forest_growth',3),('touched_growth',5)]:
        src=read(name+'.lean')
        if name=='support_overlap':
            names=['one_exit_coset','first_domain_inv']
            assert re.fullmatch('support_overlap [0-9a-f]{64}',lines[at])
        else:
            names=[s.split()[2] for s in src if s.startswith('#print axioms ')]
            assert lines[at]==name+' '+digest(src)
            assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b','\n'.join(src))
        assert len(names)==cnt
        at+=1
        for n in names:
            assert lines[at]=="'Kourovka.«20.12»."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            at+=1
    assert at==len(lines)
    if '--build-logs' in sys.argv:assert lines==lean_lines()
    print('PASS 14 new printed axiom lists and 2 earlier dependencies',digest(lines))
def six_record():
    from six_paths import shape,setup,red
    lines=read('six-paths.log')
    done=0
    for k,n in [(57,1208),(91,1216)]:
        branches=0
        P=setup(k)[2]
        for (a,b),signs,L,R in shape(k):
            fields=lines[done].split()
            done+=1
            assert fields[:5]==['PASS',str(k),str(a),str(b),''.join('+' if s>0 else '-' for s in signs)]
            assert fields[5::2]==['swap','pivot','branches'] and len(fields)==11
            swap,pivot,cnt=map(int,fields[6::2])
            assert swap in (0,1)
            if swap:L,R=R,L
            assert 0<=pivot<len(P)*len(L)
            assert cnt==len({red(p+q) for p in P for q in R})
            branches+=cnt
        assert n==branches
        import ast
        head,summary=lines[done].split('{')
        assert head==f'PASS circuit {k} translations {n} '
        counts=ast.literal_eval('{'+summary)
        assert set(counts)=={'direct','identical','pair'} and sum(counts.values())==n
        assert all(type(x) is int and x>0 for x in counts.values())
        done+=1
    assert done==130 and lines[done:]==['PASS all 128 signed splits and 2424 translations']
    print('PASS six-entry record coverage, 128 signed splits and 2424 translations',digest(lines))
def inspect(lines,tag,needed,limit):
    passed=set()
    sums=Counter()
    assert len(lines)==len(needed)+1
    for i,line in zip(sorted(needed),lines[:-1],strict=True):
        a=line.split()
        assert a[:2]==[tag,str(i)]
        if a[2]=='OPEN':
            assert len(a)==4 and 0<=int(a[3])<=limit
            continue
        assert a[2]=='PASS' and len(a)==12
        it,n,m,bn,bm,tr,hints=map(int,a[3:10])
        assert 0<it<=limit and 0<bn<=n<=bn+tr and 0<bm<m==bm+3*tr and tr>=it and hints>0
        assert all(re.fullmatch('[0-9a-f]{64}',s) for s in a[10:])
        sums.update(tables=1,variables=n-bn,joins=tr,hints=hints)
        passed.add(i)
    assert lines[-1]==f'COMPLETE {tag} {len(passed)} limit {limit}'
    return passed,sums
def controls(lines,tag,ids,limit):
    pos=next((k for k,s in enumerate(lines) if ' PASS ' in s),None)
    for bad in [lines[1:],lines[:-1]+['COMPLETE '+tag+' 999 limit '+str(limit)],lines[1:2]+lines[1:]]:
        try:inspect(bad,tag,ids,limit)
        except AssertionError:continue
        raise RuntimeError('bad order/length accepted')
    if pos is None:return
    for j,val in [(5,'0'),(8,'0'),(9,'0'),(10,'?')]:
        bad=lines.copy()
        row=bad[pos].split();row[j]=val;bad[pos]=' '.join(row)
        try:inspect(bad,tag,ids,limit)
        except AssertionError:continue
        raise RuntimeError('bad count or digest accepted')
def run(tag):
    old=previous(tag)
    known=set()
    total=Counter()
    def batch(stem,limit,subset):
        assert subset<=old and known.isdisjoint(subset)
        if tag=='444':assert subset.isdisjoint({0,5})
        name='bridge-'+stem+'.log'
        lines=read(name)
        hit,stats=inspect(lines,tag,subset,limit)
        controls(lines,tag,subset,limit)
        known.update(hit)
        total.update(stats)
        print('PASS',name,len(hit),'of',len(subset),'hints',stats['hints'],digest(lines),flush=True)
        if '--replay' in sys.argv and hit:
            subprocess.run([sys.executable,'-B','-u','bridge_search.py',tag,'--limit',str(limit),
                *(['--pivot'] if stem=='pivot' else []),
                '--replay',name,'--out',str(ROOT/'.work'/('repeat-'+stem+'.log'))],check=True,
                stdout=sys.stderr)
        return subset-hit
    if tag=='354':
        a=batch('projected',1000,{i for i in old if i>=149})
        b=batch('disjoint',1100,{i for i in old if i<149})
        a=batch('deep',3400,a)
        a=batch('final',7200,a)
        assert a=={464}
        a=batch('pivot',6500,a)
        assert not a
        b=batch('early',2600,b)
        b0={i for i in b if 28<=i<61}
        b1=batch('middle',4400,b0)
        assert old-known==a|(b-b0)|b1
        marks=read('marks-354.txt')
        assert len(marks)==1336
        assert all(len(s.split(' | ')[1].split())==(2 if i<149 else 3) for i,s in enumerate(marks))
        assert not (old-known)&set(range(149,1336))
        from matching_four import PENDING
        assert old-known==PENDING
        print('PASS all 1187 projected-triangle patterns excluded, indices 149 through 1335')
    else:
        a=batch('triangles',1200,{i for i in old if i>=16})
        b=batch('pairs',2100,{i for i in old if i<16}-{0,5})
        a=batch('more',4600,a)
        assert old-known==a|b|{0,5}
    assert total['tables']==len(known)
    print('PASS',tag,'previously open',len(old),'new',len(known),'left',len(old-known),
          'auxiliary variables',total['variables'],'joins',total['joins'],'RUP hints',total['hints'])
    print('REMAINING',tag,intervals(old-known),flush=True)
    return total
if __name__=='__main__':
    replay_log('audit_continuation.py','continuation-audit.log')
    replay_log('audit_five.py','five-audit.log')
    replay_log('five_paths.py','five-paths.log')
    replay_log('check_five_words.py','five-words.log')
    six_record()
    verify_lean()
    both=run('444')+run('354')
    replay_log('matching_four.py','matching-four.log')
    assert both==Counter(tables=366,variables=178064,joins=2392015,hints=270856316)
    print('PASS totals',dict(both),'left',423-both['tables'])
