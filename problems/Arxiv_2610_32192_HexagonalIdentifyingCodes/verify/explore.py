"""Exact residual-clause automata for the honeycomb identifying-code problem.
Usage: python -B explore.py 5 1.  Use --make for the C++ implementation.
"""
from math import gcd
from time import perf_counter
import argparse

def closed(v):
    x,y,s=v
    e=2*s-1
    return {v,(x,y,1-s),(x+e,y,1-s),(x,y+e,1-s)}

def templates():
    rows=set()
    for s in (0,1):
        v=(0,0,s)
        n=closed(v)
        def add(h):
            x,y,_=min(h)
            rows.add(tuple(sorted((i-x,j-y,t) for i,j,t in h)))
        add(n)
        for w in set.union(*(closed(u) for u in n))-{v}:
            add(n ^ closed(w))
    assert len(rows)==11 and sorted(map(len,rows))==[4]*5+[6]*6
    return sorted(rows)

def linearize(a,b,z=None):
    assert a>=b>=0 and a
    g=gcd(a,b)
    p,q=a//g,b//g
    c=pow(q,-1,p) if p>1 else 0
    d=(q*c-1)//p
    assert q*c-p*d==1
    # The physical order within the same period is variable, up to an odd shift.
    if z is None:
        z=(b-a)//2
    def bit(x,y,s):
        return 2*(g*(q*x-p*y)+(-d*x+c*y)%g)+s*(2*z+1)
    def inv(n):
        s=n%2
        k,t=divmod((n-s*(2*z+1))//2,g)
        return (c*k+p*t,d*k+q*t,s)
    period=2*g
    bands=[set() for _ in range(period)]
    for row in templates():
        for t in range(g):
            h={bit(x+p*t,y+q*t,s) for x,y,s in row}
            lo=min(h)
            bands[lo%period].add(sum(1<<(j-lo) for j in h))
    return [sorted(r) for r in bands],bit,inv

def minimal(seq):
    ans=[]
    for v in sorted(set(seq)):
        if not any(w&v==w for w in ans):
            ans.append(v)
    return tuple(ans)

def graph(bands,cap=500000):
    # Reachable states from all ones. New constraints are added on the 0 branch.
    m=len(bands)
    todo=[(i,()) for i in range(m)]
    ids={x:j for j,x in enumerate(todo)}
    arcs=[]
    for i,state in todo:
        dest=[]
        for b in (0,1):
            if b==0 and (1 in state or 1 in bands[i]):
                dest.append(-1)
                continue
            x= ((i+1)%m, minimal(v>>1 for v in (state if b else state+tuple(bands[i])) if not v&b))
            j=ids.get(x)
            if j is None:
                if len(ids)>=cap: raise ValueError("state limit")
                j=len(ids)
                ids[x]=j
                todo.append(x)
            dest.append(j)
        arcs.append(dest)
    return arcs

def check_cycle(bits,bands):
    n=len(bits)
    assert n%len(bands)==0
    for i in range(n):
        for mask in bands[i%len(bands)]:
            assert any(bits[(i+j)%n] for j in range(mask.bit_length()) if (mask>>j)&1)

def run(a,b,z=None,make=False,cap=500000):
    bands,bit,inv=linearize(a,b,z)
    if make:
        print(a,b,(b-a)//2 if z is None else z,len(bands))
        for r in bands: print(len(r),*r)
        return
    t=perf_counter()
    print(a,b,'bandwidth',max(v.bit_length()-1 for r in bands for v in r),flush=True)
    arcs=graph(bands,cap)
    print('states',len(arcs),'s',perf_counter()-t,flush=True)
    from sweep import CPU,search
    import numpy as np
    cost,bits,history,H=search(np.asarray(arcs,dtype=np.int32),bands,CPU())
    print(cost,'history',history,'H',H,'cycle',len(bits),''.join(map(str,bits)),'s',perf_counter()-t,flush=True)
    return cost,bits

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('a',type=int)
    ap.add_argument('b',type=int)
    ap.add_argument('--z',type=int,default=None)
    ap.add_argument('--make',action='store_true')
    ap.add_argument('--cap',type=int,default=500000)
    run(**vars(ap.parse_args()))

