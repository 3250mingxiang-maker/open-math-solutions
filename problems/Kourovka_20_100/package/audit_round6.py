"""Cross-file checks for the Round 6 paper proof.
Does not rerun the large integer sweeps or prove the paper lemmas.
"""
from pathlib import Path
import json,re
from math import gcd
from collections import Counter
from ast import literal_eval
from audit_round2 import read,home
from recheck_central import prime
from central_verify import elementary
from bounds6 import BANDS
from convex6 import lengths

def lean():
    original=home.parent.parent/'datasets/formal-conjectures/FormalConjectures/Kourovka/20_100.lean'
    assert original.read_text(encoding='utf-8-sig')==read('original.lean')
    reports=[]
    for f,num in [('Partial',12),('OnePair',3),('Grow',4),('Middle',7),('Shift',5),('Absorb',9),('Flow',5)]:
        src=read(f+'.lean')
        assert not re.search(r'\b(sorry|axiom|unsafe|admit|implemented_by)\b',src)
        thms=re.findall(r'^#print axioms ([\w.]+)$',src,re.M)
        lines=read('leancheck6/'+f+'.log').strip().splitlines()
        assert len(lines)==num==len(thms)
        for name,line in zip(thms,lines):
            assert line.startswith("'Kourovka.«20.100».") and line.endswith((
                "."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "."+name+"' depends on axioms: [propext, Quot.sound]"))
        reports+=lines+['PASS '+f]
    assert read('check_lean6.log').strip().splitlines()==reports
    assert read('leancheck6/Flow.log').strip()==read('Flow.lean.log').strip()
    print('PASS exact original statement, seven Lean builds and',len(reports)-7,'standard axiom reports')

def small():
    log=read('full_small6.log')
    assert 'PASS integer sieve 16384 near 3689 far 1' in log
    assert 'PASS all recorded factors and 4108 modular witnesses' in log
    rows=read('central_candidates.txt').splitlines()
    assert len(rows)==16383
    cert=json.loads(read('central_witnesses.json'))
    assert cert['limit']==16384 and len(cert['tests'])==4108
    mm=Counter()
    for n,p,mode,q,*args in cert['tests']:
        assert prime(p) and p>n+1 and gcd(p-1,q)==1
        mm[mode,q]+=1
    assert mm['complement',1]==3406
    assert [mm['middle',d] for d in (1,3,5,7,11)]==[636,41,21,3,1]
    print('PASS small integer and witness record counts')

def short():
    log=read('full_gap6.log').strip().splitlines()
    expected=Counter()
    for d in range(1,6145):
        for width in range(4+d%2,d+1,2):
            if width==d:expected['odd' if d%2 else 'even']+=1
            elif 2*width<=d:expected['short']+=1
    assert sum(expected.values())==4715522
    # The older run checked additional unnecessary off-center indices
    # through 2048. Filter its records to the exact case split now used.
    extra=set()
    for f in ['offcenter','gap5','gap5b']:
        for s in read(f+'.log').splitlines():
            if not s.startswith('extra '):continue
            d,j,p=map(int,s.split()[1:4])
            if j>=2 and (2*(2*j+d%2)<=d or 2*j+d%2==d):
                extra.add((d,j,p))
    powers=Counter()
    for s in log:
        if not s.startswith('field '):continue
        d,j,p,u,r,t=map(int,s.split()[1:])
        extra.remove((d,j,p))
        assert prime(p) and p>16384 and gcd(u,p-1)==1
        E=elementary(d,p,1)
        assert not E[j] and not E[d-j]
        W=elementary(d,p,u)
        assert (int(W[j]),int(W[d-j]))==(r,t) and (r or t)
        powers[u]+=1
    assert not extra and powers=={3:8,5:14,7:2,11:1}
    found=re.fullmatch(r'PASS complements 6144 tests (\d+) (\{.*?\}) exceptions (\d+) (\{.*?\})',log[-1])
    assert found and int(found[1])==sum(expected.values()) and literal_eval(found[2])==expected
    assert int(found[3])==sum(powers.values()) and literal_eval(found[4])==powers
    print('PASS independently counted complements',dict(expected),'and all',sum(powers.values()),'exceptional powered coefficients')

def diagonal():
    count=total=0
    for p in range(17,163842,8):
        if not prime(p):continue
        N=p-1
        first=max(16385,2*N//5+1)
        last=min(65536,N-6145,(191*N+199)//200)
        if first<=last:
            count+=1
            total+=last-first+1
    assert count==3104 and total==59911908
    stats=Counter()
    for line in read('diagonal5.txt').splitlines():
        n,p,u,j,v=map(int,line.split())
        assert gcd(p-1,u)==1 and j in [n//2,(n+1)//2] and 0<v<p
        stats[u]+=1
    assert len(read('diagonal5.txt').splitlines())==867
    assert read('full_diagonal6.log').splitlines()[-1].startswith(
      f'PASS replay 2 163841 primes {count} pairs {total} whole rows {count} witnesses 867 powers {dict(sorted(stats.items()))} seconds ')
    print('PASS count from (42)',count,'primes',total,'pairs, full differential replay recorded')

def numerics():
    sol=read('solution.md')
    rows=[tuple(map(int,x[1:-1].split('|'))) for x in sol.splitlines() if re.fullmatch(r'\|(?:\d+\|){9}',x)]
    assert len(rows)==len(BANDS)==11
    records=read('bounds6.log').strip().splitlines()
    for row,actual,report in zip(rows,BANDS,records):
        assert row[:7]==actual
        top,k,r,rf,rb,h,H,L,P=row
        vals=literal_eval(report.split('cycles ')[1].split(' sum ')[0])
        assert tuple(t for pair in vals for t in pair)==lengths[top]
        assert int(report.split('sum ')[1])==P==sum(lengths[top])
        assert int(report.split('bound ')[1].split()[0])==L
    assert records[-1]=='PASS density intervals 556 cut intervals 69435 cycle budgets 33'
    assert read('convex6.log').strip().endswith('densities .399 to .955')
    assert read('recheck6.log').strip().endswith('PASS numeric dependencies and illustrative tests')
    assert 'PASS walks 392810' in read('layers6.log')
    print('PASS certificate rows, cycle lengths, comparison runs and replay records')

def files():
    sol=read('solution.md')
    result=json.loads(read('RESULT.json'))
    assert result['round']==6 and result['problem_id']=='Kourovka_20_100'
    assert result['status']=='CANDIDATE_PAPER_PROOF' and result['direction']=='proved'
    assert result['lean_verified'] is False and result['python_verified'] is True and result['hard_barrier'] is False
    assert 'Round 6 · CANDIDATE_PAPER_PROOF' in sol and '## 38.' in sol
    assert sorted(int(x) for x in re.findall(r'\\tag\{(\d+)\}',sol))==list(range(1,55))
    for a,b in [(r'\[',r'\]'),(r'\(',r'\)')]:
        assert sol.count(a)==sol.count(b)
    for link in re.findall(r'\]\(([^()]+)\)',sol):
        if link.startswith('#'):assert 'id="'+link[1:]+'"' in sol
        elif '://' not in link:assert (home/link).exists(),link
    fs=result['files']
    assert len(fs)==len(set(fs))
    for f in fs:
        assert (home/f).is_file(),f
        if f.endswith('.py'):compile(read(f),f,'exec')
    print('PASS metadata and',len(fs),'files, links, equations 1..54 and Python syntax')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    lean()
    small()
    short()
    diagonal()
    numerics()
    files()
