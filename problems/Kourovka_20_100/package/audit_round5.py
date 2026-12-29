"""Audit the current attempt, without rerunning the large computations.
The numerical inequalities used by the new proofs are themselves rerun.
"""
from audit_round4 import (check_lean, check_runs, middle, records, logs, lean_absorption,
                          new_runs, read, home)
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from math import gcd, isqrt
import json,re

def lean5():
    assert read('Partial.round5.log').strip()==read('Partial.round2.log').strip()
    src=read('Grow.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',src)
    names=re.findall(r'^#print axioms (\w+)$',src,re.M)
    assert names==['reflect_keep','insert_keep','extend_keep','grow_one']
    report=read('Grow.lean.log').strip().splitlines()
    assert len(report)==len(names)
    for name,line in zip(names,report):
        assert line==f"'Kourovka.«20.100».Grow.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    print('PASS fresh Partial dependency and four standard Grow axiom reports')

def inequalities():
    from bounds5 import basics,small_q,large_q,reach,directed
    buf=StringIO()
    with redirect_stdout(buf):
        for f in (basics,small_q,large_q,reach,directed):f()
        print('PASS all Round 5 numerical inequalities')
    assert buf.getvalue().strip()==read('bounds5.log').strip()
    print('PASS rerun of rational inequalities and growth checks')

def gap5():
    total=0
    for s,lo,hi in [('gap5',2049,4096),('gap5b',4097,6144)]:
        lines=read(s+'.log').splitlines()
        extras=[tuple(map(int,x.split()[1:])) for x in lines if x.startswith('extra ')]
        assert len(extras)==len(set(extras))==11
        assert all(lo<=d<=hi and j>=2 and 2*(2*j+d%2)<=d and f>=p>16384 for d,j,p,t,f in extras)
        cnt=sum((d-2*(d%2))//4 for d in range(lo,hi+1))
        total+=cnt
        assert lines[-1]==f'PASS gap {lo} {hi} pairs {cnt-1024} centers 1024 extra 11'
    assert total==4192256
    checks=read('checks5.log').strip().splitlines()
    assert len(checks)==6 and all(line.startswith("PASS ") for line in checks)
    for substring in ['additional odd centers 2048','1571840 even centers 1024','2620416 even centers 1024',
                      '22 {3: 7, 5: 13, 7: 2}','11808 with repetitions 10006 shortened 11740 reflected cells 5260',
                      '96 owners released by disjoint cycles 240']:
        assert any(substring in line for line in checks)
    print('PASS 4192256 gap pairs, 22 residuals, walk and repair records')

def diagonal():
    from diagonal5 import primes
    log=read('diagonal5.log').strip().splitlines()
    assert log[0]=='PASS diagonal vs descending integer recurrence 2321'
    stats=Counter()
    entries=set()
    for line in read('diagonal5.txt').splitlines():
        n,p,u,j,v=map(int,line.split())
        assert (n,p) not in entries
        entries.add((n,p))
        assert 16385<=n<=65536 and p-1>=n+6145 and p%8==1
        assert 2*(p-1)<5*n and 200*(p-n)>9*(p-1)
        assert gcd(u,p-1)==1 and j in (n//2,(n+1)//2) and 0<v<p
        assert all(p%k for k in range(2,isqrt(p)+1))
        stats[u]+=1
    count=total=whole=0
    for name,lo,hi in [('replay5',2,65537),('replay5b',65538,110000),('replay5c',110001,163841)]:
        these=Counter()
        for line in read('diagonal5.txt').splitlines():
            n,p,u,j,v=map(int,line.split())
            if lo<=p<=hi:these[u]+=1
        k=m=0
        for p in primes(hi):
            if p<lo:continue
            N=p-1
            low=max(16385,2*N//5+1)
            top=min(65536,N-6145,(191*N+199)//200)
            if low<=top:
                k+=1
                m+=top-low+1
        count+=k;total+=m;whole+=(k+31)//32
        r=read(name+'.log').strip().splitlines()
        assert r[-1].startswith(f'PASS replay {lo} {hi} primes {k} pairs {m} whole rows {(k+31)//32} witnesses {sum(these.values())} powers {dict(sorted(these.items()))} seconds ')
    assert log[-1].startswith(f'PASS range 16385 65536 primes {count} pairs {total} witnesses {len(entries)} powers {dict(sorted(stats.items()))} seconds ')
    print('PASS diagonal records',count,'primes',total,'pairs',len(entries),'witnesses',whole,'whole rows')
    from range5 import ranges
    buf=StringIO()
    with redirect_stdout(buf):
        assert ranges()==(4005477,4194217)
    assert buf.getvalue().strip()==read('range5.log').strip()
    assert 'primes 72141 pairs 82734426425 series terms 71213583956' in buf.getvalue()
    print('PASS remaining arithmetic ranges and endpoints')

def report():
    data=json.loads(read('RESULT.json'))
    assert data['round']==5 and data['problem_id']=='Kourovka_20_100'
    assert data['status']=='PARTIAL_PROGRESS' and data['direction']=='open'
    assert data['lean_verified'] is False and data['python_verified'] is True
    assert data['hard_barrier'] is False
    files=data['files']
    assert len(files)==len(set(files))
    for name in files:
        assert (home/name).is_file(),name
        if name.endswith('.py'):compile(read(name),name,'exec')
    text=read('solution.md')
    for piece in ('Round 5 · PARTIAL_PROGRESS',r'1\le n\le65536',r'n\ge4005478',
                  r'n+6145\le N=p-1',r'200(N-n+1)>9N','82,734,426,425'):
        assert piece in text,piece
    assert all(x in data['summary'] for x in ['65,536','4,005,478','6,144'])
    assert sorted(map(int,re.findall(r'\\tag\{(\d+)\}',text)))==list(range(1,43))
    for left,right in [(r'\[',r'\]'),(r'\(',r'\)')]:
        assert text.count(left)==text.count(right)
    for link in re.findall(r'\]\(([^()]+)\)',text):
        if link in ('split_certificates','uniform_certificates'):
            assert (home/link).is_dir() and any((home/link).glob('*.json')),link
        elif '://' not in link:
            assert (home/link).is_file(),link
    print('PASS current metadata, Python syntax, tags 1..42, links and manifest',len(files),'files')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    check_lean()
    check_runs(44)
    middle()
    records()
    logs()
    lean_absorption()
    new_runs()
    lean5()
    inequalities()
    gap5()
    diagonal()
    report()

