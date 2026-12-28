"""Reproduce and verify the high binary rank maximum searches."""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import json
from pathlib import Path
import subprocess

BASE = Path(__file__).resolve().parent


def convert(r,q,v,t):
    if q%2 and r:
        # Combine the last binary coordinate and the odd coordinate by CRT.
        b = 1 << (r-1)
        d = t if t%2 == v//b else t+q
        return v%b + b*d
    return v + t*(1<<r)


def instance(r,q,exe):
    raw = subprocess.run([str(exe.resolve()),str(r),str(q)],text=True,
                         check=True,capture_output=True)
    data = json.loads(raw.stdout)
    assert data['r']==r and data['q']==q
    binary = 2**r
    group = [2]*r+[q] if q%2==0 or r==0 else [2]*(r-1)+[2*q]
    positions = data['positions']
    size = data['maximum']
    assert len(positions)==size and len(data['trials'])==len(data['nodes'])==size+1
    assert len({tuple(a) for a in positions}) == size
    assert all(0<=v<binary and 0<=t<=q//2 and (v or t) for v,t in positions)
    # Recover a signing by a full enumeration of the subsets of the output.
    subsets = [(0,0)]
    for v,t in positions:
        subsets += [(x^v,(b+t)%q) for x,b in subsets]
    assert len(subsets)==2**size
    table = {}
    for i,z in enumerate(subsets):
        table[z] = i if z not in table else None
    mask = next(a for a in table.values() if a is not None)
    witness = sorted(convert(r,q,v,(-t if mask & (1<<i) else t)%q)
                     for i,(v,t) in enumerate(positions))
    assert len(set(witness))==size and min(witness)>0 and max(witness)<q*binary
    # Recheck with ordinary modular coordinates in invariant factor order.
    acc = [tuple(0 for _ in group)]
    for a in witness:
        v = []
        for m in group:
            a,b = divmod(a,m)
            v.append(b)
        assert a==0
        more = [tuple((b+c)%d for b,c,d in zip(v,x,group,strict=True)) for x in acc]
        assert acc[0] not in more
        acc.extend(more)
    return dict(n=q*binary,g=group,maximum=size,witness=witness,
                r=r,q=q,trials=sum(data['trials']),nodes=sum(data['nodes']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--engine',type=Path,default=BASE/'.local/binary')
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    old = {tuple(j['factors']):j['maximum'] for name in ['census','noncyclic']
           for j in map(json.loads,(BASE/(name+'.jsonl')).read_text().splitlines())}
    with args.output.open('x') as dest:
        for q in (3,5,12):
            for r in range(7):
                if q*2**r>192:
                    break
                row = instance(r,q,args.engine)
                g = tuple(row['g'])
                if row['n']<192:
                    assert row['maximum']==old[g], (row,old[g])
                else:
                    assert g not in old
                print(json.dumps(row,separators=(',',':')),file=dest,flush=True)
                print(g,row['maximum'],row['trials'],row['witness'],flush=True)


if __name__=='__main__':
    main()
