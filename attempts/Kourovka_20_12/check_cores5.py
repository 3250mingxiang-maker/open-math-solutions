"""Independent local four-letter-core certificates and partition audit."""
if not __debug__:raise RuntimeError('assertions required')
from check_forks import (Formula, tagged, T, M, K, catalogue, clean, inv, F, extend,
                         certify, hashfile, previous)
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import sys,lzma,json

def bases():
    return previous()-{int(l.split()[1]) for s in ('fork5','fork5b') for l in Path(s+'.log').read_text().splitlines()}

def parts():
    # All partitions of the four labelled core copies (restricted-growth words).
    for h in product(range(4),repeat=4):
        if h[0]==0 and all(h[j]<=max(h[:j])+1 for j in range(1,4)):yield h

def target(i):
    L,Y=catalogue(M)[i]
    assert len(Y)==2 and set(''.join(L))==set('0123')
    k=''.join(Y).count('4')
    assert k in (1,2)
    n=next(h for h,e in reversed(list(enumerate(Y))) if (e.endswith('4') if k==2 else '4' not in e))
    return (' '.join(L),Y[n]),n

def coverage():
    # Blocks are connected components of the intersection graph. Each of the
    # four extra copies is attached to a block other than its own.
    assert len(list(parts()))==15
    needed=set()
    for i in sorted(bases()):
        L,Y=catalogue(M)[i]
        tag,s=target(i)
        seen=0
        for p in parts():
            blocks=set(p)
            for t in product(blocks,repeat=4):
                if any(x==y for x,y in zip(p,t)):continue
                if any(p.count(u)==1 and t.count(u)<2 for u in blocks):continue
                if any(t.count(u)==0 for u in blocks):continue
                pos=lambda letter,j:(t if letter=='4' else p)[j]
                if any(pos(a,2*r)!=pos(b,2*r+1) for r,(a,b) in enumerate(Y)):continue
                seen+=1
                # Follows from the two exact labels in the proposed marking.
                d=p[2*s]
                assert '4'!=Y[s][0] and pos(Y[s][1],2*s+1)==d
                assert (p.count(d),t.count(d))==((2,2) if '4' in Y[s] else (3,1))
                needed.add(tag)
        assert seen
        print('SPLIT',i,seen,*tag)
    return needed

def core(L):
    A=[b'',bytes([F+1]),bytes([F+2])]
    edges=tagged(T,L.split())
    B={0:b''}
    # Solve on a spanning tree. Every step determines a single new letter.
    for size in range(1,4):
        i,j,k,l=next((i,j,k,l) for e in edges for (i,j),(k,l) in (e,e[::-1]) if j in B and l not in B)
        B[l]=clean(inv(A[k])+A[i]+B[j])
    U=[B[i] for i in K]
    P=[[clean(a+b) for b in U] for a in A]
    assert all(P[i][j]==P[k][l] for ((i,j),(k,l)) in edges)
    assert len(set(sum(P,[])))==9
    return A,U,sorted(set(sum(P,[])))

def build(i,record,needed):
    (L,e),n,m,units,joins=record
    assert (L,e) in needed
    A,T0,P=core(L)
    f=Formula()
    for a,b in combinations(P,2):f.emit(-f.eq(a,b))
    a,b=map(int,e)
    q=T0[a]
    z=bytes([F+3]);w=bytes([F+4])
    U=[b'']
    if b<4:U.append(clean(inv(T0[b])+q))
    U.append(z)
    for x,y in combinations(U,2):f.emit(-f.eq(x,y))
    f.emit(-f.eq(q,w))
    for t in T0:f.emit(-f.eq(q,t+z))
    allQ=[clean(t+c) for t in T0 for c in U]+([q,w] if b==4 else [w])
    assert allQ.count(q)==2 and len(allQ)==(10 if b==4 else 13)
    outputs=Counter(clean(x+y) for x in A for y in allQ)
    for u,r in outputs.items():
        if r==1:f.emit(*sorted(set(f.eq(u,v) for v in outputs if v!=u)))
    flags=[]
    for x in A:
        other={-f.eq(x+q,y+t) for y in A if y!=x for t in allQ}
        flags.append(f.yes(sorted(other)))
    f.emit(*flags)
    used=set()
    for x,y,z in combinations(sorted(outputs),3):
        t=sorted([f.eq(x,y),f.eq(y,z),f.eq(z,x)])
        if 1 in t or tuple(t) in used:continue
        used.add(tuple(t))
        a,b,c=t
        if a==b:f.emit(-a,c)
        elif b==c:f.emit(-b,a)
        else:f.tri(a,b,c)
    return extend(f,i,record,(len(U),len(allQ)-4*len(U)),A)

def main():
    needed=coverage()
    bank=Path('cores5.xz');log=Path('cores5.log')
    folder=Path('.work/cores5');folder.mkdir(exist_ok=True)
    collect='--collect' in sys.argv
    if collect:
        records={}
        for p in Path('.work').glob('local5-*.json'):
            rec=json.loads(p.read_bytes())
            if tuple(rec[0]) in needed:records[tuple(rec[0])]=rec
        assert set(records)==needed
        bank.write_bytes(lzma.compress(json.dumps([records[k] for k in sorted(needed)],separators=(',',':')).encode(),preset=4))
    rows=json.loads(lzma.decompress(bank.read_bytes()))
    assert [tuple(r[0]) for r in rows]==sorted(needed)
    lines=[]
    for i,rec in enumerate(rows):
        payload=json.dumps(rec,separators=(',',':')).encode()
        line=certify(i,payload,needed,folder,build)
        print(line,flush=True);lines.append(line)
    result='\n'.join(lines)+'\n'
    if collect:log.write_bytes(result.encode())
    else:assert log.read_text()==result
    print('PASS',len(bases()),'tables',len(lines),'local systems',hashfile(bank))
if __name__=='__main__':main()

