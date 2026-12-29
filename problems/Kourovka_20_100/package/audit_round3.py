"""Consistency audit for the writeup, theorem sources, logs and candidate records.
Use the commands in Section 17.4 for actual regeneration and the modular replay.
"""
from collections import Counter
from math import isqrt, gcd
import re
import json
from audit_round2 import home,read,check_lean,check_runs

def middle():
    src=read('Middle.lean')
    log=read('Middle.lean.log').strip().splitlines()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',src)
    names=re.findall(r'^#print axioms (\w+)$',src,re.M)
    assert names==['alternation','sorted_bits','midpoint','survivor','middle_test',
                   'coefficient_minor','coefficient_test']
    assert len(log)==len(names)
    for th,line in zip(names,log):
        assert line=="'Kourovka.«20.100».Middle."+th+"' depends on axioms: [propext, Classical.choice, Quot.sound]",line
    print('PASS middle coefficient source and seven standard axiom reports')

def records():
    rows={}
    vals=read('central_candidates.txt').splitlines()
    assert len(vals)==16383
    for n,line in enumerate(vals,2):
        i,h,l,r=line.split()
        assert n==int(i) and int(h)>0
        rows[n]=[int(l,16),int(r,16)]
    assert int(h)==121672
    assert sum(a>1 for a,b in rows.values())==3689
    assert [(n,b) for n,(a,b) in rows.items() if b!=1]==[(46,97)]
    cert=json.loads(read('central_witnesses.json'))
    assert cert['limit']==16384 and len(cert['tests'])==4108
    jobs=set()
    counts=Counter()
    for n,p,mode,q,*w in cert['tests']:
        assert (n,p) not in jobs and n in rows and n+1<p
        assert all(p%k for k in range(2,isqrt(p)+1)) and gcd(q,p-1)==1
        jobs.add((n,p))
        col=int(p>2*n)
        assert rows[n][col]%p==0
        rows[n][col]//=p
        if mode=='middle':
            j,v=w
            assert j in (n//2,(n+1)//2) and 0<v<p
        else:
            assert mode=='complement' and q==1 and w==[(p-1-n)//2]
        counts[mode,q]+=1
    assert all(pair==[1,1] for pair in rows.values())
    assert counts=={('complement',1):3406,('middle',1):636,('middle',3):41,
                    ('middle',5):21,('middle',7):3,('middle',11):1}
    print('PASS 16383 recorded integer rows and complete factor accounting for 4108 witnesses')

def logs():
    key={'central_sieve':'PASS exact central sieve through 16384',
         'central_verify':'PASS all candidates through 16384',
         'recheck_central':'PASS all recorded factors and 4108 modular witnesses',
         'offcenter':'PASS off-center d <= 2048 p > 16384',
         'center_holes':'PASS centered d <= 2048 p > 16384',
         'short_complement':'PASS for d <= 320 and p > 16384',
         'check_bridge':'PASS signed tag lists 2..14',
         'check_support':'PASS direct expansions with variable cuts and frequencies 278',
         'check_core':'PASS planted 63-index repairs 92',
         'directed_bounds':'PASS all directed switching inequalities',
         'rank_bridge':'PASS full rank modulo constants 31201 orbits covering 524097 sets',
         'span_bridge':'DONE cases 30 target absent from span [(7, 6)]'}
    for stem,msg in key.items():
        lines=read(stem+'.log')
        assert msg in lines and 'Traceback' not in lines,stem
    assert 'PASS independent complete integer rows through 2048' in read('recheck_central.log')
    assert 'through 2048 pairs 1024 extra 0' in read('center_holes.log')
    assert 'through 2048 pairs 1047552 extra 6' in read('offcenter.log')
    extras=[list(map(int,line.split()[1:])) for line in read('offcenter.log').splitlines() if line.startswith('extra ')]
    assert len(extras)==6
    sol=read('solution.md')
    for row in extras:assert '| '+' | '.join(map(str,row))+' |' in sol
    print('PASS generation, replay, support, rank, complement and switching logs',len(key))

def report():
    data=json.loads(read('RESULT.json'))
    assert data['problem_id']=='Kourovka_20_100' and data['round']==3
    assert data['status']=='PARTIAL_PROGRESS' and data['direction']=='open'
    assert data['hard_barrier'] is False and data['lean_verified'] is False
    assert data['python_verified'] is True
    files=data['files']
    assert len(set(files))==len(files)
    for f in files:
        assert (home/f).is_file(),f
        if f.endswith('.py'):compile(read(f),f,'exec')
    assert '16,384' in data['summary'] and '2,048' in data['summary']
    sol=read('solution.md')
    assert '16385\\le n<M' in sol and '1\\le n\\le16384' in sol
    assert sorted(map(int,re.findall(r'\\tag\{(\d+)\}',sol)))==list(range(1,18))
    assert sol.count(r'\[')==sol.count(r'\]') and sol.count(r'\(')==sol.count(r'\)')
    for path in re.findall(r'\]\(([^()]+)\)',sol):
        if '://' not in path:assert (home/path).exists(),path
    print('PASS metadata, manifest, Python syntax, tags and writeup links',len(files),'files')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    check_lean()
    check_runs(44)
    middle()
    records()
    logs()
    report()
