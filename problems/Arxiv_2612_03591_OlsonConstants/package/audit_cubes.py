"""Stand-alone second verification of the finite initial-deletion jobs.

This program imports no other part of the submission. Once the catalog
and the conditional claims have been checked, redo the finite implication
with a different enumeration. Recorded counts play no role.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import defaultdict
import gzip
import json
from math import prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BASE=Path(__file__).resolve().parent


def required(projection,proof,records):
    determined=defaultdict(list)
    for n,m,l in proof['claims']:
        determined[n].append((m,l))
    conditional=defaultdict(list)
    for n,m,l,h in proof['anchors']:
        conditional[n].append((m,l,h))
    proof_set={}
    for inv,k,earlier in projection:
        n=prod(inv)
        if earlier or any(j<=k and l%inv[-1]==0 for j,l in determined[n]):
            continue
        options=[(h,j) for j,l,h in conditional[n] if k>=j and l%inv[-1]==0]
        assert options and tuple(inv) not in proof_set
        proof_set[tuple(inv)]=min(options)
    assert len(proof_set)==len(records)>0
    chosen=set()
    for r in records:
        key=tuple(r['g'])
        assert key not in chosen
        chosen.add(key)
        assert proof_set.get(key)==(r['b'],r['m'])
    return proof_set


def compute(executable,group,bound,m):
    assert all(y>=2 and y%x==0 for x,y in zip((1,)+group,group))
    assert 321<=prod(group)<=550 and 26<=m<=40 and bound in {32,49,52,54}
    visits=[]
    for stage in [4,5]:
        if stage==5 and bound==32:
            continue
        if len(group)>stage:
            visits.append([])
            continue
        process=subprocess.run([executable,str(stage),str(m),str(bound),*map(str,group)],
                               capture_output=True,check=True,text=True)
        label,*counts=process.stdout.split()
        assert label=='ok' and len(counts)==3 and not process.stderr
        a,b,c=map(int,counts)
        assert 0<=c<=b<=a
        visits.append([a,b,c])
    return visits


def compile_second_verify(exe):
    subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native',
                    '-Wall','-Wextra',BASE/'audit_cubes.cpp','-o',exe],check=True)


def main():
    projection=json.loads((BASE/'projection.json').read_text())['proof']
    proof=json.loads(gzip.decompress((BASE/'descent.json.gz').read_bytes()))
    records=[json.loads(t) for t in (BASE/'cubes.jsonl').read_text().splitlines()]
    jobs=required(projection,proof,records)
    index=next(i for i,r in enumerate(records) if r['b']>32)
    for corrupt in (records[:index]+records[index+1:],records+[records[index]],
                    [r if j!=index else dict(r,b=32) for j,r in enumerate(records)]):
        try:
            required(projection,proof,corrupt)
        except AssertionError:
            continue
        raise AssertionError("broken input admitted")
    base=BASE/'.local'
    base.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=base) as temp:
        exe=Path(temp)/'second'
        compile_second_verify(exe)
        totals=[0,0]
        for i,(group,(goal,m)) in enumerate(jobs.items(),1):
            counts=compute(exe,group,goal,m)
            for t,items in enumerate(counts):
                if items:
                    totals[t]+=items[0]
            if i%10==0:
                print('Independent cube checks',i,'of',len(jobs),flush=True)
    print('Independent cube checks completed',len(jobs),
          'triples and five-axis sets',*totals,'three mutations rejected')


if __name__=='__main__':
    main()
