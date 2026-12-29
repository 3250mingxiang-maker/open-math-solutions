"""Quick provenance and cross-file audit, not a substitute for determinant replay."""
from pathlib import Path
from random import Random
import json
import re

home=Path(__file__).resolve().parent


def read(p):
    return (home/p).read_text(encoding='utf-8-sig')


def check_lean():
    total=0
    for file,count in [('Partial',12),('Shift',5),('Sections',3),('OnePair',3)]:
        src=read(file+'.lean')
        log=read('Partial.round2.log' if file=='Partial' else file+'.lean.log')
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',src)
        checks=re.findall(r'^#print axioms ([\w.]+)$',src,re.M)
        assert count==len(checks)==len(log.strip().splitlines())
        for th,line in zip(checks,log.strip().splitlines()):
            assert line.endswith("."+th+"' depends on axioms: [propext, Classical.choice, Quot.sound]"),line
        total+=count
    ref=home.parent.parent/'datasets/formal-conjectures/FormalConjectures/Kourovka/20_100.lean'
    if ref.exists():
        assert read('original.lean')==ref.read_text(encoding='utf-8-sig')
        print('PASS original theorem text against local reference, normalizing newlines')
    print('PASS Lean sources and standard axiom reports',total)


def check_orders(n,uniform):
    # Derive every row and minor index directly from the seeds. No permanent code.
    m=n//2
    if uniform:
        width=(m+1)*(m+2)//2 if n%2 else (m+1)*m
        rows_required=width+3*m
        width-=1
    else:
        width=m+1
        rows_required=2*width
    rows=[]
    gen=Random(n+20100)
    while len(rows)<rows_required:
        p=gen.sample(range(1,n+1-int(uniform)),n-int(uniform))
        if uniform and not n%2:
            for i in range(m):
                rows.append(p[:i]+p[i+1:]+[p[i]])
        else:
            offset=len(p)-m-1
            for i in range(offset,len(p)):
                if n%2 and not uniform:
                    rows.append(p[:i]+p[i+1:]+[p[i]])
                else:
                    rows.append(p[:offset]+[p[i]]+p[offset:i]+p[i+1:])
    certdir='uniform_certificates' if uniform else 'split_certificates'
    data=json.loads(read(f'{certdir}/{n}.json'))
    if uniform:
        gen=Random(n+10020)
        tests=[gen.sample(range(len(rows)),width) for _ in range(2)]
    else:
        tests=[list(range(i*width,(i+1)*width)) for i in range(2)]
    assert data==dict(n=n,orders=rows,tests=tests),(n,uniform)
    assert all(sorted(b)==list(range(1,n+1-int(uniform))) for b in rows)
    return len(rows),len(tests)


def check_runs(hi):
    log=read('split_bounds.log')+'\n'+(read('split_44.log') if hi>=44 else '')
    unif='\n'.join(read(f'uniform_{x}.log') for x in ['bounds','extra','big'])
    total=0
    for uniform,lo,end in [(False,26,hi),(True,21,31)]:
        rows=tests=0
        for n in range(lo,end+1):
            r,t=check_orders(n,uniform)
            rows+=r
            tests+=t
            if uniform:
                v={21:23**5,27:29**6,29:31**7}.get(n,1)
                assert re.search(rf'^{n} trial 2 .* residual {v} s [0-9.]+\nPASS uniform {n}$',unif,re.M),n
            else:
                assert re.search(rf'^{n} batch 2 trial 1 det_bits \d+ gcd 1 seconds [0-9.]+\nPASS {n} all p > {n+1}$',log,re.M),n
        total+=tests
        print('PASS seeds, orders, minor indices and recorded results',lo,end,'uniform',uniform,
              'rows',rows,'minors',tests)
    print('PASS total saved minor specifications',total)


def report(hi):
    result=json.loads(read('RESULT.json'))
    assert result['status']=='PARTIAL_PROGRESS' and result['direction']=='open'
    assert result['python_verified'] and not result['lean_verified']
    assert result['round']==2 and result['hard_barrier'] is False
    files=result['files']
    assert len(set(files))==len(files) and all((home/f).is_file() for f in files)
    assert f'n ≤ {hi}' in result['summary']
    sol=read('solution.md')
    assert f'1\\le n\\le{hi}' in sol and f'{hi+1}\\le n<M' in sol
    assert set(re.findall(r'\\tag\{(\d+)\}',sol))==set('123456')
    assert sol.count(r'\[')==sol.count(r'\]') and sol.count(r'\(')==sol.count(r'\)')
    for path in re.findall(r'\]\(([^()]+)\)',sol):
        if '://' not in path:assert (home/path).exists(),path
    print('PASS result, file manifest and writeup links',len(files),'listed artifacts')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    import sys
    check_lean()
    hi=int(sys.argv[1]) if len(sys.argv)>1 else 44
    check_runs(hi)
    if len(sys.argv)==1:report(hi)

