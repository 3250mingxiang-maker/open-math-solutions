"""Verify the conditional initial steps of audit_descent.py.

Every required job comes from a compatible path and an invariant factor
tuple, never from the file of recorded counts. Recompute every search.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
import gzip
import json
from math import prod
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def build(exe):
    run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',
         '-Wall','-Wextra',HERE/'cube.cpp','-o',exe],check=True)


def check(exe,group,m,b):
    assert type(m) is int and 26<=m<=40
    assert type(b) is int and b in (32,49,52,54)
    assert 321<=prod(group)<=550
    assert all(type(k) is int and k>=2 for k in group)
    assert all(t%s==0 for s,t in zip(group,group[1:]))
    reports=[]
    for dim,target in [(4,32)]+([(5,b)] if b>32 else []):
        if len(group)>dim:
            reports.append([])
            continue
        res=run([exe,str(dim),str(m),str(target),*map(str,group)],check=True,
                capture_output=True,text=True)
        words=res.stdout.split()
        assert len(words)==7 and words[0]=='verified' and not res.stderr,res
        counts=list(map(int,words[1:]))
        assert all(x>=0 for x in counts)
        if dim==4:
            assert counts[3]<counts[4]==m-1
        assert counts[-1]==0
        reports.append(counts)
    return dict(g=list(group),m=m,b=b,records=reports)


def lines(jobs):
    base=HERE/'.local'
    base.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=base) as folder:
        exe=Path(folder)/'cube'
        build(exe)
        for i,(g,m,b) in enumerate(jobs,1):
            data=check(exe,g,m,b)
            if i%10==0 or i==len(jobs):
                print('Verified cubes',i,'of',len(jobs),flush=True)
            yield json.dumps(data,separators=(',',':'))+'\n'


def match(records,reference):
    assert len(records)==len(reference)
    for row,expected in zip(records,reference,strict=True):
        assert row==expected,(row,expected)


def verify(jobs):
    assert len(set(g for g,m,b in jobs))==len(jobs)
    previous=(HERE/'cubes.jsonl').read_text().splitlines(keepends=True)
    assert len(previous)==len(jobs)>0
    fresh=list(lines(jobs))
    match(fresh,previous)
    for bad in [previous[1:],['{}\n']+previous[1:],previous+previous[:1]]:
        try:
            match(fresh,bad)
        except AssertionError:
            continue
        raise AssertionError("accepted a mutated cube record")
    print('Cube bounds',dict(Counter(b for g,m,b in jobs)),
          'three altered files rejected',flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',type=Path)
    opt=p.parse_args()
    from audit_descent import coverage
    data=json.loads(gzip.decompress((HERE/'descent.json.gz').read_bytes()))
    left,jobs=coverage(data['claims'],data['anchors'])
    assert not left
    if opt.write:
        with opt.write.open('x') as f:
            for line in lines(jobs):
                f.write(line)
                f.flush()
    else:
        verify(jobs)


if __name__=='__main__':
    main()
