"""Round 5 coverage, provenance and proof verification. Run in the attempt directory.
The normal pass reconstructs *every* formula from checked group witnesses.
--replay also regenerates the LRAT traces and checks all positive hints.
"""
if not __debug__:raise RuntimeError('assertions required')
import sys,os,re,json,lzma,subprocess,hashlib
from collections import Counter
from pathlib import Path
from copy import deepcopy
from audit_round4 import read,digest,intervals
import check_forks as f
import check_cores5 as c
import check_connect5 as g
import check_equal5 as b
import short5

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
REPLAY='--replay' in sys.argv
TEMP=Path('.work/audit5')
TEMP.mkdir(exist_ok=True)
TOT=Counter()
def bank(name):return json.loads(lzma.decompress(Path(name+'.xz').read_bytes()))
def records(name,data,left,fn,kind):
    lines=read(name+'.log')
    assert len(lines)==len(data)>0
    counts=Counter()
    for (i,record),line in zip(data.items(),lines,strict=True):
        i=int(i)
        payload=json.dumps(record,separators=(',',':')).encode('ascii')
        fields=line.split()
        assert fields[0:2]==['PASS',str(i)] and len(fields)==13
        meta=list(map(int,fields[2:11]))
        assert hashlib.sha256(payload).hexdigest()==fields[12] and meta[-1]>0
        if REPLAY:
            assert f.certify(i,payload,left,TEMP,fn)==line
        else:
            proof,stats=fn(i,record,left)
            assert [*stats,proof.count,len(proof.rows)]==meta[:-1],(name,i)
            p=TEMP/'formula.cnf'
            f.emit_dimacs(p,proof)
            assert f.hashfile(p)==fields[11]
        counts.update(dict(systems=1,joins=meta[4],units=meta[5],clauses=meta[7],hints=meta[8]))
    TOT.update({kind+'_'+k:v for k,v in counts.items()})
    print('PASS',name,'systems',counts['systems'],'joins',counts['joins'],'units',counts['units'],
          'hints',counts['hints'],'bank',f.hashfile(Path(name+'.xz')),'log',digest(lines),flush=True)
def nochange():
    ref=Path('../../datasets/formal-conjectures/FormalConjectures/Kourovka/20_12.lean')
    assert read(ref)==read('original.lean')
    def definition(path):
        s='\n'.join(read(path))
        return s[s.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert definition('original.lean')==definition('partial.lean')
    print('PASS reference and ordered definition',digest(read(ref)))
    src=read('radius5.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b','\n'.join(src))
    names=[t.split()[2] for t in src if t.startswith('#print axioms ')]
    lines=read('round5-axioms.log')
    assert len(names)==5 and lines==["'Kourovka.«20.12»."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    if '--build-logs' in sys.argv:assert read('.work/triad/radius5.log')==lines
    print('PASS 5 axiom lists',digest(lines),'Lean source',digest(src))
def rejection(call):
    try:call()
    except AssertionError:return
    raise AssertionError('accepted an incorrect proof step')
def negative():
    left,data=bank('fork5')
    i=8;left=frozenset(left)
    record=data[str(i)]
    assert record[0] and record[4]
    for key in range(4):
        r=deepcopy(record)
        if key==0:r[0][0][1]=10000
        if key==1:r[3]=[1]
        if key==2:r[4][0][1]=-1
        if key==3:r[4][0][-1]=10**9
        rejection(lambda:f.reconstruct(i,r,left))
    rejection(lambda:f.reconstruct(i,record,left-{i}))
    print('PASS rejected invalid substitution, unit, rotation, joined word and removed index')
def diagonals():
    b.boundaries()
    done=set()
    for name in ('diag5','diag5b'):
        conditional,rows=bank(name)
        assert conditional is True and set(map(int,rows)).isdisjoint(done)
        done.update(map(int,rows))
        for i,r in rows.items():
            assert (not r[3])==(int(i) in {29,97,99,100})
        records(name,rows,True,b.build,'diagonal')
    assert done==b.indices()
    print('PASS 444 diagonal restrictions',intervals(done),'main exclusions 0')
def main():
    nochange()
    if '--prior' in sys.argv:
        proc=subprocess.run([sys.executable,'-B','audit_round4.py'],stdout=subprocess.PIPE,check=True)
        assert proc.stdout.decode('utf8').splitlines()==read('round4-audit.log')
    print('PASS earlier ledger',digest(read('round4-audit.log')))
    first=f.previous()
    current=set(first)
    def batch(letter,required,mode):
        name='fork5'+letter
        allowed,rows=bank(name)
        assert sorted(required)==allowed and set(required)<=first and current<=set(required)
        assert all(str(int(k))==k and int(k) in current for k in rows)
        assert all((steps[0] if steps and isinstance(steps[0],str) else 'standard')==mode for steps,*_ in rows.values())
        if mode=='path':
            assert set(rows)=={'64'}
            print('PATH conflict clauses',len(rows['64'][0][3]) if len(rows['64'][0])==4 else 0)
        records(name,rows,frozenset(allowed),f.reconstruct,'main')
        current.difference_update(map(int,rows))
    for letter in ('','b'):batch(letter,first,'standard')
    assert len(current)==13 and c.bases()==current
    print('INTERMEDIATE 13',intervals(current))
    need=c.coverage()
    cores=bank('cores5')
    assert [tuple(x[0]) for x in cores]==sorted(need) and len(cores)==11
    records('cores5',dict(enumerate(cores)),need,c.build,'local')
    short5.audit()
    batch('c',first,'standard')
    start11=set(current)
    assert len(start11)==11
    batch('d',first,'standard')
    for x in 'efg':batch(x,start11,'tree')
    assert sorted(current)==g.residual()
    start5=set(current)
    print('INTERMEDIATE 5',intervals(start5))
    need=g.audit()
    connect=bank('connect5')
    assert [tuple(x[0][:2]) for x in connect]==sorted(need)
    records('connect5',dict(enumerate(connect)),need,g.build,'local')
    for x in 'hik':batch(x,start11,'tree')
    batch('j',start5,'girth')
    assert current=={64}
    batch('l',start5,'path')
    assert not current
    diagonals()
    negative()
    print('PASS checked input systems',dict(TOT))
    print('PASS 354 previous',len(first),'removed',len(first)-len(current),'remaining',len(current))
    print('REMAINING 354',intervals(current) or 'none')
    remaining,=[x for x in read('round4-audit.log') if x.startswith('REMAINING 444 ')]
    assert remaining.split()[2]=='0-5,11-15,29-30,33,35,85,88-89,94,97,99-100,102,109'
    print(remaining)
    print('PASS positive-hint LRAT replay' if REPLAY else 'PASS full group reconstruction and formula digests. Use --replay to regenerate LRAT.')
if __name__=='__main__':main()
