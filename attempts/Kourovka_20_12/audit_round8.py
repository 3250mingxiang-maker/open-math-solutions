"""Rebuild all Round 8 group clauses. Optionally regenerate and verify LRAT.

Run without -O. No SAT packages are needed for reconstruction. With --replay,
cadical and check_rup must be installed as described in solution.md.
"""
if not __debug__: raise RuntimeError('assertions required')
import argparse, json, lzma, os, re, subprocess, sys
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from audit_round4 import read, digest, intervals
from check_forks import certify, emit_dimacs, hashfile
from check_six import DD
from signed8 import main_cover, diagonal_cover
from branches8 import case8, data7, invol, relator, taskfile, opportunities, events
from mergers7 import counts
from extend8 import rebuild8
import diagonal8

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
TEMP=Path('.work/audit8')
TEMP.mkdir(exist_ok=True,parents=True)
BANK=Path('round8.xz')
LEDGER=Path('round8.log')
OPEN5=(1,3)  # local equations only. These are NOT in the proof bank.
def pack(rec):
    return json.dumps(rec,separators=(',',':')).encode('ascii')

def inputs(args):
    ref=Path('../../datasets/formal-conjectures/FormalConjectures/Kourovka/20_12.lean')
    assert read(ref)==read('original.lean')
    def ordered(f):
        s='\n'.join(read(f))
        return s[s.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert ordered(ref)==ordered('partial.lean')
    assert digest(read(ref))=='0cb5e786ceb4383bc18fc19c1ce887f4d46f388af1e853a0e1c3e0b266af3c3e'
    print('PASS reference and ordered definition',digest(read(ref)))
    src=read('crossing8.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b','\n'.join(src))
    ns=[s.split()[2] for s in src if s.startswith('#print axioms ')]
    lines=read('round8-axioms.log')
    assert len(ns)==len(set(ns))==len(lines)==10
    assert set(ns)==set(re.findall(r'^theorem (\w+)','\n'.join(src),re.M))
    for n,line in zip(ns,lines,strict=True):
        header="'Kourovka.«20.12».CrossEight."+n+"' depends on axioms: ["
        assert line.startswith(header) and line.endswith(']')
        assert set(line[len(header):-1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    if args.build_logs: assert read('.work/triad/crossing8.log')==lines
    print('PASS Lean',len(ns),'axiom lists',digest(lines),'source',digest(src))
    prev=read('round7-audit.log')
    if args.prior:
        r=subprocess.run([sys.executable,'-B','audit_round7.py'],stdout=subprocess.PIPE,check=True)
        assert r.stdout.decode('utf-8-sig').splitlines()==prev
    assert 'REMAINING 444 '+intervals(set(DD)-{0,1}) in prev
    assert digest(prev)=='bdf2ba95f82504e1e0dd34215a432d3e0c2c22b27923d480cd36c2f798b66ca7'
    print('PASS prior ledger',digest(prev),'444',intervals(set(DD)-{0,1}))

def enumeration():
    import girth8,graph8
    print("PASS edge maps, orientations and triangles",graph8.check())
    print('PASS crossing and short-cycle bounds',girth8.cover())
    meta={}
    for i in (2,3):
        reps,ev,H=main_cover(i)
        assert reps==case8(i)
        a,b,c,Q,R,S,T,I,X,Y=data7(i)
        assert H==T and set(w for m,w in reps if m=='inner')==I[0]
        assert I[1]<={relator(invol(i,w)) for w in I[0]}
        assert ev==set(map(frozenset,opportunities(i))) and len(set(events(i)))==len(ev)
        from rank6 import identity,inverse
        from cover7 import encode
        direct=[encode(identity(s+inverse(t+((-5,) if a!=b else ()))))
                for (a,s),(b,t) in opportunities(i)]
        assert direct==events(i)
        assert counts(i)=={0:27024,1:4848,2:234}
        for j,(m,w) in enumerate(reps):
            meta[f'm{i}-{j}']=(i,j,m,w or b'4of43')
        print('PASS signed cover',i,dict(Counter(m for m,w in reps)),'disjoint fours',sum(counts(i).values()))
    from signed8 import five_cover
    from fifth8 import cover5,cases5
    assert five_cover()==cover5()
    assert cases5()==[(m,min(o)) for m,rows in zip(('inner','row','column'),five_cover()) for o in rows]
    print('PASS signed cover 5',list(map(len,cover5())))
    import local8
    assert local8.check()==[(1,24,40,1,1),(3,24,41,1,0)]
    print('PASS local output comparisons 5',local8.check())
    sizes=[tuple(map(len,local8.shifts(j))) for j in (1,3)]
    assert sizes==[(24,24,4734),(23,22,4465)]
    print('PASS local shift covers 5',sizes)
    for j,(m,w) in enumerate(cases5()):
        meta[f'm5-{j}']=(5,j,m,w)
    opts,js=diagonal_cover()
    assert opts==diagonal8.base()[2] and js==diagonal8.cases()
    for j in js: meta[f'd13-{j}']=(13,j,'opposite' if j<12 else 'local',opts[j])
    assert len(meta)==120 and len(set(meta))==120
    for j in OPEN5:
        i,t,m,w=meta.pop(f'm5-{j}')
        assert (i,t,m)==(5,j,'inner')
        print('OPEN',f'm5-{j}',m,w.decode())
    assert len(meta)==120-len(OPEN5)
    print('PASS diagonal 13',len(opts),'equations, 4 invalid, 12 opposite and 6 local')
    return meta

def collect(meta):
    records={};lines=[]
    for k,(i,j,m,w) in meta.items():
        f=Path(f'.work/dg8-{j}.json') if i==13 else taskfile(i,j)
        raw=f.read_bytes()
        line,=read(f.with_suffix('.log'))
        assert line.startswith(f'PASS {j} {i} ') and line.endswith(sha256(raw).hexdigest())
        records[k]=json.loads(raw)
        assert pack(records[k])==raw
        lines.append(' '.join((k,m,w.decode(),line)))
    BANK.write_bytes(lzma.compress(pack(records),preset=3))
    LEDGER.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))

def must_fail(fn,*a):
    try: fn(*a)
    except AssertionError: return
    raise AssertionError('accepted corrupt record')

def match(keys,meta):
    assert list(keys)==list(meta)

def controls(records,meta):
    must_fail(match,list(records)[:-1],meta)
    must_fail(match,[*records,'d13-21'],meta)
    for i in (2,13):
        k=next(k for k in records if meta[k][0]==i and records[k][3])
        bad=deepcopy(records[k])
        bad[3][0][1]=-1
        must_fail(rebuild8 if i==2 else diagonal8.build13,meta[k][1],bad,i)
    bad=deepcopy(records['m3-43'])
    bad[2].append(1)
    must_fail(rebuild8,43,bad,3)
    bad=deepcopy(records['m2-40'])
    if len(bad)==4: bad.append([])
    bad[4].append([[[1,5]],0,0])
    must_fail(rebuild8,40,bad,2)
    tested_after=False
    for k,(i,j,m,w) in meta.items():
        if i==13 or len(records[k])<5:continue
        for c in records[k][4]:
            if c[0]=='after' and c[3]:
                from after8 import check_after
                from extend8 import remap
                p,_=rebuild8(j,records[k],i)
                check_after(p,remap(i,j),c)
                bad=deepcopy(c)
                bad[3][0][0]='f'
                must_fail(check_after,p,remap(i,j),bad)
                print('PASS rejected invalid post-substitution join')
                tested_after=True
                break
        if tested_after: break
    if 'm5-1' in records: assert tested_after
    print('PASS rejected extra and missing cases, invalid rotations at both builders, false unit and invalid pivot')

def main():
    ap=argparse.ArgumentParser()
    for opt in ['collect','build-logs','prior','replay']:
        ap.add_argument('--'+opt,action='store_true')
    ap.add_argument('--also-replay',nargs='+',default=[])
    args=ap.parse_args()
    inputs(args)
    meta=enumeration()
    if args.collect: collect(meta)
    recs=json.loads(lzma.decompress(BANK.read_bytes()))
    match(recs,meta)
    assert set(args.also_replay)<=set(meta)
    ledger=read(LEDGER)
    totals=defaultdict(Counter)
    for (k,(i,j,m,w)),line in zip(meta.items(),ledger,strict=True):
        build=diagonal8.build13 if i==13 else rebuild8
        rec=recs[k]
        raw=pack(rec)
        fields=line.split()
        assert fields[:3]==[k,m,w.decode()] and len(fields)==16
        p,stats=build(j,rec,i)
        assert all(type(x) is int for x in stats)
        assert stats[:2]==(i,2 if i==13 else 0)
        assert all(all(0<abs(t)<=p.count for t in row) for row in p.rows)
        f=TEMP/'formula.cnf'
        emit_dimacs(f,p)
        hints=int(fields[13])
        assert hints>0
        expected=' '.join(map(str,['PASS',j,*stats,p.count,len(p.rows),hints,hashfile(f),sha256(raw).hexdigest()]))
        assert ' '.join(fields[3:])==expected,k
        if args.replay or k in args.also_replay:
            assert certify(j,raw,i,TEMP,build)==expected
            print('REPLAY',k,hints,flush=True)
        totals[i,m].update(systems=1,joins=stats[4],units=len(rec[2]),conflicts=stats[5]-len(rec[2]),
                           clauses=len(p.rows),hints=hints)
    for (i,m),cnt in totals.items(): print('PASS',i,m,dict(cnt))
    controls(recs,meta)
    print('PASS bank',hashfile(BANK),'ledger',digest(ledger))
    print('PASS TOTAL',dict(sum(totals.values(),Counter())))
    print('REMAINING 444',intervals(set(DD)-{0,1,2,3}-(set() if OPEN5 else {5})))
    print('REMAINING DIAGONAL none')
    print('PASS group witnesses and DIMACS digests. Use --replay to regenerate LRAT.')

if __name__=='__main__': main()

