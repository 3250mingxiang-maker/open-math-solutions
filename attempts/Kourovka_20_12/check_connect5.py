"""Force connectivity of all suffixes. Independent of PySAT and native discovery."""
if not __debug__:raise RuntimeError('assertions required')
from check_forks import (Formula, catalogue, M, certify, extend, F, inv, clean, hashfile)
from check_cores5 import parts,core,bases,target
from pathlib import Path
from collections import Counter
from itertools import product,combinations
import sys,json,lzma

def residual():
    removed={int(l.split()[1]) for x in 'cdefg' for l in Path('fork5'+x+'.log').read_text().splitlines()}
    p=bases()-removed
    assert p=={11,35,64,72,126}
    return sorted(p)

def audit():
    need=set()
    cert={tuple(r[0]) for r in json.loads(lzma.decompress(Path('cores5.xz').read_bytes()))}
    for i in residual():
        L,Y=catalogue(M)[i]
        assert all(q[1]=='4' and q[0]!='4' for q in Y)
        L=' '.join(L)
        counts=Counter()
        for p in parts():
            U=set(p)
            if len(U)==1:continue
            for t in product(U,repeat=4):
                if any(p[j]!=t[j+1] for j in (0,2)):continue
                if any(t.count(u)==0 or (p.count(u)==1 and t.count(u)<3) for u in U):continue
                sizes=sorted((p.count(u),t.count(u)) for u in U)
                if sizes==[(2,2),(2,2)]:
                    # Choose exactly the same cross mark as in check_cores5.
                    tag,k=target(i)
                    assert tag in cert and p[2*k]==t[2*k+1]
                    counts['previous']+=1
                elif sizes==[(2,1),(2,3)]:
                    need.add((L,'-'))
                    counts['two']+=1
                else:
                    assert sizes==[(1,3),(3,1)]
                    j,=[j for j in (0,2) if p.count(p[j])==3]
                    assert p[j]==t[j+1]
                    need.add((L,Y[j//2]))
                    counts['three']+=1
        print('SPLIT',i,dict(counts))
    assert len(need)==15
    return need

def build(i,record,need):
    tag,_,_,_,_=record
    L,e=tag[:2]
    assert (L,e) in need and len(tag) in (2,3)
    base=tag[2] if len(tag)==3 else 0
    assert type(base) is int and base in range(4)
    A,B,_=core(L)
    B=[clean(b+inv(B[base])) for b in B]
    P=sorted({clean(a+b) for a in A for b in B})
    assert len(P)==9 and B[base]==b''
    f=Formula()
    for x,y in combinations(P,2):f.emit(-f.eq(x,y))
    z,w=bytes([F+3]),bytes([F+4])
    marked=e!='-'
    U=[b'',z,w] if marked else [b'',z]
    q=B[int(e[0])] if marked else w
    for x,y in combinations(U,2):f.emit(-f.eq(x,y))
    if marked:
        assert e[1]=='4'
        for k in U[1:]:
            for b in B:f.emit(-f.eq(q,b+k))
    suffixes=[clean(b+u) for b in B for u in U]+[q]
    outputs=Counter(clean(x+y) for x in A for y in suffixes)
    for x,r in outputs.items():
        if r==1:f.emit(*sorted({f.eq(x,y) for y in outputs if x!=y}))
    if marked:
        assert suffixes.count(q)==2
        f.emit(*(f.yes(sorted({-f.eq(a+q,x+y) for x in A for y in suffixes if x!=a})) for a in A))
    seen=set()
    for x,y,z in combinations(sorted(outputs),3):
        t=tuple(sorted((f.eq(x,y),f.eq(x,z),f.eq(y,z))))
        if 1 in t or t in seen:continue
        seen.add(t)
        a,b,c=t
        if a==b:f.emit(-a,c)
        elif b==c:f.emit(-b,a)
        else:f.tri(a,b,c)
    return extend(f,i,record,(len(U),1),A,girth=len(tag)==3)

def main():
    need=audit()
    bank=Path('connect5.xz');log=Path('connect5.log')
    folder=Path('.work/connect5');folder.mkdir(exist_ok=True)
    collect='--collect' in sys.argv
    if collect:
        records={}
        for p in Path('.work').glob('more5-*.json'):
            rec=json.loads(p.read_bytes())
            records[tuple(rec[0][:2])]=rec
        assert set(records)==need
        bank.write_bytes(lzma.compress(json.dumps([records[k] for k in sorted(need)],separators=(',',':')).encode(),preset=4))
    rows=json.loads(lzma.decompress(bank.read_bytes()))
    assert [tuple(r[0][:2]) for r in rows]==sorted(need)
    lines=[]
    for i,rec in enumerate(rows):
        payload=json.dumps(rec,separators=(',',':')).encode()
        line=certify(i,payload,need,folder,build)
        print(line,flush=True);lines.append(line)
    result='\n'.join(lines)+'\n'
    if collect:log.write_bytes(result.encode())
    else:assert log.read_text()==result
    print('PASS',len(residual()),'tables',len(lines),'local systems',hashfile(bank))
if __name__=='__main__':main()
