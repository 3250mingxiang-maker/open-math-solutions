"""Independent upper bounds, lower witnesses and negative tests through 128 or 192.

No imported submission code. The only data read are the conjectured maxima.
The executable uses a separately written search pinned by unordered triples.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
from math import prod
import os
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent


def groups(bound):
    # If a1 | ... | ad, put v1=a1 and vi=ai/a(i-1).
    # The product of the divisors is v1**d * v2**(d-1) * ... * vd.
    def extend(prefix,d,room):
        if d==0:
            yield prefix
            return
        x=1 if prefix else 2
        while x**d<=room:
            t=x*(prefix[-1] if prefix else 1)
            yield from extend(prefix+(t,),d-1,room//x**d)
            x+=1
    for d in range(bound.bit_length()):
        yield from extend((),d,bound)


def codes(g):
    def digits(v):
        for q in g:
            v,y=divmod(v,q)
            yield y
        assert not v
    return [tuple(digits(i)) for i in range(prod(g))]


def check_example(g,reps,target):
    # Work with literal subsets, reconstruct signs at a uniquely represented
    # sum, then directly test the free set after negating those positions.
    assert len(reps)==target
    assert all(0<x<prod(g) for x in reps) and len(set(reps))==target
    labels=codes(g)
    def add(a,b):
        return tuple((x+y)%q for x,y,q in zip(a,b,g,strict=True))
    def neg(a):
        return tuple((-x)%q for x,q in zip(a,g,strict=True))
    all_sums=[labels[0]]
    for i in reps:
        all_sums+= [add(t,labels[i]) for t in all_sums]
    assert len(all_sums)==1<<target
    seen={}
    for mask,value in enumerate(all_sums):
        seen[value]=mask if value not in seen else None
    pick=next(m for m in seen.values() if m is not None)
    actual=[neg(labels[x]) if (pick>>j)&1 else labels[x] for j,x in enumerate(reps)]
    assert len(set(actual))==len(actual)
    support={labels[0]}
    for x in actual:
        step={add(s,x) for s in support}
        assert labels[0] not in step
        support|=step
    assert set(seen)=={add(t,all_sums[pick]) for t in support}


def execute(exe,g,d):
    p=run([exe,str(d+1),*map(str,g)],text=True,stdout=PIPE,stderr=PIPE,check=True)
    assert not p.stderr
    output=p.stdout.splitlines()
    positive=([d] if d else [])+([3+prod(g)%(d-2)] if d>=4 else [])
    assert len(output)==1+len(positive)
    word,anchors,tested=output[0].split()
    assert word=='pass' and min(int(anchors),int(tested))>=0,(g,d,output)
    for line,expected in zip(output[1:],positive,strict=True):
        flag,a,t,*w=line.split()
        assert flag=='found' and min(int(a),int(t))>=0,(g,d,line)
        check_example(g,list(map(int,w)),expected)
    return int(anchors),int(tested),len(positive)


def instances(limit):
    assert limit in (128,192)
    all_types=sorted(groups(limit),key=lambda t:(prod(t),t))
    assert len(set(all_types))==len(all_types)=={128:247,192:372}[limit]
    assert set(map(prod,all_types))==set(range(1,limit+1))
    params={}
    for line in (ROOT/'maxima.jsonl').read_text().splitlines():
        item=json.loads(line)
        if item['n']<=limit:
            g=tuple(item['g'])
            assert g not in params and item['n']==prod(g)
            params[g]=item['maximum']
    assert set(params)==set(all_types)
    for g,d in params.items():
        assert type(d) is int and d>=0 and d*d<2*prod(g)
    return [(g,params[g]) for g in all_types]


def build(exe,wide):
    options=['-DEXTENDED'] if wide else []
    run([os.environ.get('CXX','g++'),'-std=c++20','-Wall','-Wextra','-O3',
         *options,ROOT/'audit_small.cpp','-o',exe],check=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--maxima',action='store_true',
                   help='extend the triple verification to all 372 maxima (slow)')
    args=p.parse_args()
    params=instances(192 if args.maxima else 128)
    total=anchors=mutations=0
    scratch=ROOT/'.local'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        exe=Path(tmp)/'verify-small'
        build(exe,False)
        for i,(g,d) in enumerate(params,1):
            if i==248:
                assert args.maxima
                exe=Path(tmp)/'verify-extended'
                build(exe,True)
            a,t,m=execute(exe,g,d)
            total+=t
            anchors+=a
            mutations+=m
            if i%25==0 or 230<i<=247 or i>350:
                print('Triple check',i,g,'anchors',a,'extension trials',t,flush=True)
    print('Verified',len(params),'small maxima and support profiles')
    print('Triple anchors',anchors,'extension trials',total,'false tests detected',mutations)


if __name__=='__main__':
    main()
