"""Round 7 branch coverage, group witnesses, DIMACS digests and LRAT replay.

No SAT package is required for the normal audit. Full replay regenerates the
proofs using CaDiCaL and checks their positive hints with check_rup.
"""
if not __debug__:raise RuntimeError('assertions required')
from pathlib import Path
from hashlib import sha256
from collections import Counter,defaultdict
from copy import deepcopy
import argparse,json,lzma,re,sys,subprocess,os
from audit_round4 import read,digest,intervals
from cover7 import cover
from collect7 import check0,classes0
from collect_strip7 import name1,check1,cases1
from collect_orbit7 import checkorbit,ofile,cases7,partitions7
from itertools import permutations,product
from mergers7 import opportunities,counts
from check_forks import certify,emit_dimacs,hashfile
from check_six import DD,FOUR,catalogue

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
TEMP=Path('.work/audit7')
TEMP.mkdir(exist_ok=True,parents=True)
BANK=Path('round7.xz')
LEDGER=Path('round7.log')
def pack(t):return json.dumps(t,separators=(',',':')).encode('ascii')
def inputs(args):
    ref=Path('../../datasets/formal-conjectures/FormalConjectures/Kourovka/20_12.lean')
    assert read(ref)==read('original.lean')
    def ordered(f):
        s='\n'.join(read(f))
        return s[s.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert ordered(ref)==ordered('partial.lean')
    assert digest(read(ref))=='0cb5e786ceb4383bc18fc19c1ce887f4d46f388af1e853a0e1c3e0b266af3c3e'
    print('PASS reference and ordered definition',digest(read(ref)))
    src=read('corner7.lean')+read('paths7.lean')+read('component7.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b','\n'.join(src))
    names=[s.split()[2] for s in src if s.startswith('#print axioms ')]
    lines=read('round7-axioms.log')
    assert len(names)==len(set(names))==len(lines)==28
    assert set(names)==set(re.findall(r'^theorem (\w+)','\n'.join(src),re.M))
    for n,line in zip(names,lines,strict=True):
        first="'Kourovka.«20.12»."+n+"' depends on axioms: ["
        assert line.startswith(first) and line.endswith(']')
        assert set(line[len(first):-1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    if args.build_logs:
        assert read('.work/triad/corner7.log')+read('.work/triad/paths7.log')+read('.work/triad/component7.log')==lines
    print('PASS 28 Lean axiom lists',digest(lines),'source',digest(src))
    prev=read('round6-audit.log')
    if args.prior:
        r=subprocess.run([sys.executable,'-B','audit_round6.py'],stdout=subprocess.PIPE,check=True)
        assert r.stdout.decode('utf-8-sig').splitlines()==prev
    assert 'REMAINING 444 '+intervals(DD) in prev
    assert 'PASS 444 removed 29-30,33,35,85,88-89,94,97,99-100,102,109 diagonal only 0-5,11-12,14-15' in prev
    assert digest(prev)=='bab8791afc0ad8574decd030902613eb0ff7fc84cb1d2f11e5b31bbf014eef5f'
    print('PASS prior ledger',digest(prev),'444',intervals(DD))

def enumeration():
    assert list(catalogue(FOUR)[:2])==[(('01','01'),('02','02')),(('01','01'),('02','03'))]
    a,b=cover()
    I,R,_,_=classes0()
    assert [w for m,w in a]==I+R+[b'ddgg'] and b==cases1()
    assert len(a)==25 and len(b)==61
    meta={f'm{i}-{j}':(i,j,m,w) for i,L in enumerate([a,b]) for j,(m,w) in enumerate(L)}
    # Independently enumerate arbitrary color maps modulo permutation of colors.
    # Check exactly those reversals we reuse by simultaneous middle relabeling.
    def image(fields,v):return sorted(''.join(sorted(v[int(c)] for c in pair)) for pair in fields)
    def norm(v):
        colors=list(dict.fromkeys(v))
        return ''.join(str(colors.index(t)) for t in v)
    allcases=[]
    omit=[]
    for r in [0,1]:
        for i in sorted(set(DD)-{0,1}):
            first,last=catalogue(FOUR)[i]
            cols=sorted({norm(v) for v in product(range(4),repeat=4)
                         if len(set(v))>=2 and all(v[int(u)]==v[int(t)] for u,t in (last if r else first))})
            assert cols==partitions7(i,r)
            allcases.extend((i,r,c) for c in cols)
            if r and i in (5,13,14,15):
                assert any(image(first,v)==sorted(last) and image(last,v)==sorted(first)
                           for v in permutations('0123'))
                omit.extend((i,r,c) for c in cols)
    assert len(allcases)==33 and allcases==cases7() and len(omit)==7
    for j,(i,r,c) in enumerate(allcases):
        if (i,r,c) not in omit:
            meta[f'o-{j}']=(i,j,'last' if r else 'first',c.encode())
    # The extra selection forbidden for index 13 has the parallel pair on
    # the first side. Its reduction uses index 4 only in that orientation.
    assert catalogue(FOUR)[13]==(('01','02'),('13','23'))
    assert tuple(tuple(image(L,'1032')) for L in (('01','01'),('13','23')))==catalogue(FOUR)[4]
    assert len(meta)==112
    for i in (2,3):
        assert len(opportunities(i))==43 and counts(i)=={2:234,1:4848,0:27024}
    return meta

def radii():
    # Exhaust all choices of merges between components of the middle graph.
    # Each internal stop on the shortest connecting path costs at most max(D).
    from itertools import combinations
    def bound(D):
        if len(D)==1:return D[0]
        candidates=[]
        for a,b in combinations(range(len(D)),2):
            bridge=4+3*max(D)
            unit=D[a]+bridge+D[b]
            candidates.append(bound([unit]+[z for t,z in enumerate(D) if t not in (a,b)]))
        return max(candidates)
    expected={(0,0,1):36,(0,2):12,(1,1):9}
    for D,h in expected.items():assert bound(D)==h
    for i in DD[2:]:
        for fields in catalogue(FOUR)[i]:
            t=len(set(''.join(fields)))
            D={2:(0,0,1),3:(0,2),4:(1,1)}[t]
            assert (bound(D),3+4*bound(D))=={2:(36,147),3:(12,51),4:(9,39)}[t]
    print('PASS component radii (middle,opposite) repeated 36,147 incident 12,51 disjoint 9,39')

def collect(meta):
    rec={};log=[]
    for key,(i,j,mode,w) in meta.items():
        if i>=2:f=ofile(j)
        else:f=Path('.work',(name1(mode,w) if i else f'p7-{j}')+'.json')
        raw=f.read_bytes()
        line,=read(f.with_suffix('.log'))
        assert line.startswith('PASS '+str(j)+' '+str(i)+' ') and line.endswith(sha256(raw).hexdigest())
        rec[key]=json.loads(raw)
        assert pack(rec[key])==raw
        log.append(' '.join([key,mode,w.decode(),line]))
    BANK.write_bytes(lzma.compress(pack(rec),preset=3))
    LEDGER.write_bytes(('\n'.join(log)+'\n').encode('ascii'))

def must_fail(fn,*a):
    try:fn(*a)
    except AssertionError:return
    raise AssertionError('accepted invalid input')

def match(keys,meta):
    assert list(keys)==list(meta)
def controls(rec,meta):
    must_fail(match,list(rec)[:-1],meta)
    must_fail(match,list(rec)+['m1-61'],meta)
    j=next(j for j in range(25) if rec['m0-'+str(j)][3])
    bad=deepcopy(rec[f'm0-{j}'])
    bad[3][0][1]=-1
    must_fail(check0,j,bad,None)
    bad=deepcopy(rec['m1-41'])
    bad[1][2].append(1)
    must_fail(check1,41,bad,None)
    bad=deepcopy(rec['m1-41'])
    bad[0].append('g')
    must_fail(check1,41,bad,None)
    print('PASS rejected missing and extra cases, invalid rotation, false unit and extraneous assumption')

def main():
    ap=argparse.ArgumentParser()
    for opt in ('prior','build-logs','replay','collect'):
        ap.add_argument('--'+opt,action='store_true')
    ap.add_argument('--also-replay',nargs='+',default=[])
    args=ap.parse_args()
    inputs(args)
    meta=enumeration()
    if args.collect:collect(meta)
    records=json.loads(lzma.decompress(BANK.read_bytes()))
    match(records,meta)
    assert set(args.also_replay)<=set(meta)
    lines=read(LEDGER)
    assert len(lines)==len(meta)==112
    print('PASS signed-word cover (0) 12 + 12 + 1 (1) 19 + 7 + 15 + 20')
    print('PASS indices 2,3 formal merger choices 43 each, disjoint quadruples 27024 + 4848 + 234')
    print('PASS coset cover 33 partitions, 7 by reversal, 26 systems, replacement 13 to 4')
    radii()
    systems=defaultdict(Counter)
    for (key,(i,j,mode,w)),line in zip(meta.items(),lines,strict=True):
        build=(check0,check1)[i] if i<2 else checkorbit
        rec=records[key]
        raw=pack(rec)
        parts=line.split()
        assert parts[:3]==[key,mode,w.decode()] and len(parts)==16
        p,stats=build(j,rec,None)
        assert stats[:2]==(i,int(mode=='last')) and all(type(v) is int for v in stats)
        if i>=2:assert len(rec)==4 and rec[2]==[]
        assert all(all(0<abs(t)<=p.count for t in row) for row in p.rows)
        f=TEMP/'formula.cnf'
        emit_dimacs(f,p)
        hints=int(parts[13])
        assert hints>0
        want=' '.join(map(str,['PASS',j,*stats,p.count,len(p.rows),hints,hashfile(f),sha256(raw).hexdigest()]))
        assert ' '.join(parts[3:])==want,key
        if args.replay or key in args.also_replay:
            assert certify(j,raw,None,TEMP,build)==want
            print('REPLAY',key,hints,flush=True)
        systems[i if i<2 else 'coset',mode].update(systems=1,joins=stats[4],units=stats[5],clauses=len(p.rows),hints=hints)
    for (i,mode),tot in systems.items():print('PASS',i,mode,dict(tot))
    controls(records,meta)
    print('PASS bank',hashfile(BANK),'ledger',digest(lines))
    print('PASS TOTAL',dict(sum(systems.values(),Counter())))
    print('REMAINING 444',intervals(set(DD)-{0,1}))
    print('PASS group witnesses and DIMACS digests. Use --replay to regenerate LRAT.')

if __name__=='__main__':main()
