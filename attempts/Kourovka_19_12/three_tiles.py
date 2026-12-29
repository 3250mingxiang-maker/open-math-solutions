"""Certificates for targets of type 3^k 1^(n-3k). Pure Python verifier."""
from itertools import product
from pathlib import Path
from random import Random
from collections import Counter
import json,sys
from involution_tiles import standard,permutation,cycles,intersections

DATA=Path(__file__).with_name("three_tiles.json")
def sub(t):
    vals=sorted(set(t))
    for nums in product(*(range(t.count(i)+1) for i in vals)):
        yield tuple(k for k,a in zip(vals,nums) for _ in range(a))

def cases():
    # No 3s. Counts of ones and twos are at most two each after removal.
    box=(1,1,2,2,4,4,4,5,5,5,6)
    good=[t for t in sub(box) if t and not any(
        s and s!=t and sum(s)%3==0 for s in sub(t))]
    atoms=[t for t in good if sum(t)%3==0]
    rem=[t for t in good if sum(t)%3!=0]
    assert (2,2) in rem
    blocks=atoms+[t for t in rem if t!=(2,2)]
    blocks.extend(tuple(sorted(t+(2,2))) for t in atoms if 2 not in t)
    blocks.extend([(1,2,2,2),(1,1,2,2,2)])
    cases=[(t,t,j) for t in blocks for j in range(1,sum(t)//3+1)]
    print(len(atoms),len(rem),len(blocks),"atoms, remainders, extended block list",flush=True)
    cases.extend([((1,1,1,2,2),(1,1,1,2,2),2),((2,2,3),(2,2,3),2),
                  ((2,2,2),(2,2,2),2),((2,2,2),(6,),1),((2,)*5,(10,),3)])
    return cases

def long_intersections(A,B):
    return intersections([t for t in A if len(t)>=4],[t for t in B if len(t)>=4])

def find(t,s,j,rng):
    A=standard(t); x=permutation(A); n=sum(t); d=list(range(n))
    for attempt in range(30000):
        rng.shuffle(d)
        c=list(range(n))
        for i in range(0,3*j,3):
            a,b,e=d[i:i+3]
            c[a],c[b],c[e]=b,e,a
        Y=cycles([x[i] for i in c])
        if tuple(sorted(map(len,Y)))==s and (t!=s or long_intersections(A,Y) is not None):
            return c
    raise RuntimeError((t,s,j))

def verify(t,s,j,c):
    A=standard(t)
    x=permutation(A)
    n=sum(t)
    assert sorted(c)==list(range(n)) and sum(s)==n
    assert sorted(map(len,cycles(c)))==[1]*(n-3*j)+[3]*j
    Y=cycles([x[i] for i in c])
    assert tuple(sorted(map(len,Y)))==s
    if t!=s: return
    cut=long_intersections(A,Y)
    assert cut is not None
    for z in cut:
        m=len(x)
        x[x.index(z)]=m
        x.extend([m+1,m+2,z])
        c.extend([m+1,m+2,m])
    u=sorted(h+3 if h>=4 else h for h in t)
    assert sorted(map(len,cycles(x)))==u
    assert sorted(map(len,cycles([x[i] for i in c])))==u

def main():
    if not __debug__: raise RuntimeError('Enable assertions')
    jobs=cases()
    if '--generate' in sys.argv:
        rng=Random(1912)
        rows=[dict(x=t,y=s,j=j,c=find(t,s,j,rng)) for t,s,j in jobs]
        DATA.write_text(json.dumps(rows,indent=1)+'\n',encoding='utf-8')
    rows=json.loads(DATA.read_text(encoding='utf-8'))
    assert len(rows)==len(jobs)
    for (t,s,j),row in zip(jobs,rows):
        assert (tuple(row['x']),tuple(row['y']),row['j'])==(t,s,j)
        verify(t,s,j,row['c'].copy())
    print("Verified",len(jobs),"certificates for targets with cycles of length three.")

if __name__=='__main__': main()
