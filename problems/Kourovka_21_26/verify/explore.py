"""Exact search for Kourovka 21.26, including a stronger target version.
Run catalog.py to download the catalog, then build the engine as in solution.md.
Only a single CPU worker is used. Counts are Python integers."""
if not __debug__:
    raise RuntimeError("assertions required")

import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key] = '2'
import ctypes as C
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re
import sys
import time
from math import prod
import numpy as np
from catalog import factors, entries

eng = C.CDLL(str(Path(__file__).resolve().with_name('engine.dll' if os.name == 'nt' else 'engine.so')))
def ptr(a):
    assert a.flags.c_contiguous
    return C.c_void_p(a.ctypes.data)

def pc_build(n,code):
    primes=factors(n)
    d=len(primes)
    q=np.empty(d,dtype=np.int32)
    for j in reversed(range(d)):
        code,k=divmod(code,max(primes)-1)
        q[j]=k+2
    assert sorted(q)==primes
    rel=np.zeros((d,d),dtype=np.int32)
    order=[(i,i) for i in range(d-1)]+[(i,j) for i in range(d) for j in range(i+1,d)]
    bits=code % (1<<len(order))
    code >>= len(order)
    for pos,(i,j) in enumerate(order):
        if (bits>>pos)&1:
            code,rel[i,j]=divmod(code,n)
            assert rel[i,j]!=0
    assert code==0
    result=eng.pc(n,d,ptr(q),ptr(rel))
    assert result==0, ('PC extension failed at line',-result)

def perm_build(n,code):
    dim=max(map(int,re.findall(r'\d+',code)))+1
    assert dim<=256 and re.fullmatch(r'\[[0-9(),]+\]',code)
    tables=[]
    for word in re.split(r'(?<=\)),(?=\()',code[1:-1]):
        m=bytearray(range(256))
        cycles=re.findall(r'\(([0-9,]*)\)',word)
        assert ''.join('('+v+')' for v in cycles)==word
        for cyc in cycles:
            if not cyc:
                continue
            points=[int(x) for x in cyc.split(',')]
            for a,b in zip(points,points[1:]+points[:1]):
                assert m[a]==a
                m[a]=b
        assert len(set(m))==256
        tables.append(bytes(m))
    one=bytes(range(dim))
    bfs=[one]
    pos={one:0}
    edges=[]
    for x in bfs:
        for t in tables:
            y=x.translate(t)
            if y not in pos:
                pos[y]=len(bfs)
                bfs.append(y)
                assert len(bfs)<=n
            edges.append(pos[y])
    assert len(bfs)==n
    edges=np.array(edges,dtype=np.uint16)
    result=eng.cayley(n,len(tables),ptr(edges))
    assert result==0, ('Cayley graph failed at line',-result)

def build(n,code):
    (pc_build if isinstance(code,int) else perm_build)(n,code)
    assert eng.prepare()==n

def table(n):
    a=np.empty((n,n),dtype=np.uint16)
    eng.get_table(ptr(a))
    return a

def bits(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')

def masks_for_prime(n,p,a,check=False):
    S=np.empty(a,dtype=np.uint16)
    width=(a+7)//8
    raw=np.empty((n,width),dtype=np.uint8)
    result=eng.sylow(p,a,ptr(S),ptr(raw))
    assert result==0, ('Sylow failed at line',-result)
    packed=raw.tobytes()
    intersections=[int.from_bytes(packed[j:j+width],'little') for j in range(0,len(packed),width)]
    assert intersections[0]==(1<<a)-1
    nS=n//intersections.count(intersections[0])
    assert nS%p==1 and (n//a)%nS==0
    distinct=set(intersections)
    mins=[]
    for x in sorted(distinct,key=lambda t:(t.bit_count(),t)):
        if all((x&y)!=y for y in mins):
            mins.append(x)
    core=(1<<a)-1
    for x in distinct:
        core &= x
    sizes=sorted(set(x.bit_count() for x in mins))
    assert (core in mins)==(len(mins)==1)
    reps=np.empty(nS,dtype=np.uint16)
    perm=np.empty((nS,n),dtype=np.uint16)
    assert eng.all_conjugates(ptr(S),a,ptr(reps),ptr(perm))==nS
    assert reps[0]==0
    if check:
        M=table(n)
        inv=(M==0).argmax(1)
        assert (M[inv,np.arange(n)]==0).all()
        s=set(map(int,S))
        assert {int(M[x,y]) for x in s for y in s}==s
        for g in range(n):
            conj=set(map(int,M[M[g,S],inv[g]]))
            assert s&conj=={int(y) for k,y in enumerate(S) if (intersections[g]>>k)&1}
        assert set(mins)=={x for x in distinct if not any(y!=x and y&x==y for y in distinct)}
        expected=M[M[inv[reps],:],reps[:,None]]
        assert np.array_equal(expected,perm)
    classes={m:j+1 for j,m in enumerate(mins)}
    labels=np.fromiter((classes.get(x,0) for x in intersections),dtype=np.uint16,count=n)
    eq=labels[perm]
    def convert(b):
        return [int.from_bytes(t.tobytes(),'little') for t in np.packbits(b,axis=1,bitorder='little')]
    good=convert(eq!=0)
    targets=[convert(eq==j+1) for j in range(len(mins))] if len(mins)>1 else [good]
    return dict(p=p,a=a,core=core.bit_count(),sizes=sizes,nS=nS,m=len(mins),
                good=good,targets=targets,S=S,reps=reps,mins=mins)

def scan(n,rows,prescribe):
    # Simultaneously conjugate the family to make the largest Sylow orbit standard.
    # If testing prescribed subgroups, keep *all* minimal options for this first Sylow.
    rows=sorted(rows,key=lambda r:-r['nS'])
    stages=[]
    for i,r in enumerate(rows):
        families=r['targets'] if prescribe else [r['good']]
        choices=[mask for family in families for mask in (family[:1] if i==0 else family)]
        if choices!=[(1<<n)-1]:
            stages.append(choices)
    counts=[n+1,0,0]
    def dfs(remaining,depth):
        if depth==len(stages):
            k=remaining.bit_count()
            counts[0]=min(counts[0],k)
            counts[1]=max(counts[1],k)
            counts[2]+=1
        else:
            for mask in stages[depth]:
                dfs(remaining&mask,depth+1)
    dfs((1<<n)-1,0)
    assert counts[2]==prod(len(v) for v in stages)
    assert counts[2]*rows[0]['nS']==prod(r['nS']*(r['m'] if prescribe else 1) for r in rows)
    return counts

def analyze(n,i,c,check=False):
    build(n,c)
    rows=[masks_for_prime(n,p,p**k,check) for p,k in sorted(Counter(factors(n)).items())]
    loose=scan(n,rows,False)
    tight=scan(n,rows,True) if any(r['m']>1 for r in rows) else loose
    data=[dict((k,r[k]) for k in ('p','a','core','sizes','nS','m')) |
          {'successes':r['good'][0].bit_count()} for r in rows]
    return dict(n=n,i=i,perm=isinstance(c,str),primes=data,ordinary=loose,prescribed=tight)

def summarize(data):
    unusual=[d for d in data if any(r['m']>1 for r in d['primes'])]
    varying=[d for d in data if any(len(r['sizes'])>1 for r in d['primes'])]
    print('Groups:',len(data),'orders:',len(set(d['n'] for d in data)),'perm:',sum(d['perm'] for d in data))
    print('No core intersection for some prime:',len(unusual),'varying minimal sizes:',len(varying))
    print('No core by order:',sorted(Counter(d['n'] for d in unusual).items()))
    print('At least 3 nonnormal Sylows:',sum(sum(r['nS']>1 for r in d['primes'])>=3 for d in data))
    print('Union bound inconclusive:',sum(sum(d['n']-r['successes'] for r in d['primes'])>=d['n'] for d in data))
    for key in ('ordinary','prescribed'):
        print(key,'failures:',sum(d[key][0]==0 for d in data),
              'scans:',sum(d[key][2] for d in data),
              'families:',sum(d[key][2]*max(r['nS'] for r in d['primes']) for d in data))
        print('Smallest successful fraction:',min(data,key=lambda d:Fraction(d[key][0],d['n'])))

if __name__=='__main__':
    start=time.monotonic()
    out=[]
    selected=set(map(int,sys.argv[1:]))
    file='sample.jsonl' if selected else 'catalog_results.jsonl'
    with open(file,'w',encoding='utf8') as f:
        for n,i,c in entries():
            if selected and n not in selected:
                continue
            try:
                record=analyze(n,i,c,check=bool(selected) or i==1 or not isinstance(c,int))
            except Exception:
                print('Failed:',n,i,str(c)[:120],flush=True)
                raise
            out.append(record)
            f.write(json.dumps(record,separators=(',',':'))+'\n')
            if len(out)%1000==0:
                print(len(out),n,i,round(time.monotonic()-start,1),flush=True)
                f.flush()
            if record['prescribed'][0]==0:
                print('Prescribed failure',record,flush=True)
    summarize(out)
    print('Seconds:',round(time.monotonic()-start,2))
