"""Generate necessary group clauses and replay the checked finite exclusions.
Run from the attempt directory with PYTHONHASHSEED=0. See solution.md.
"""
if not __debug__: raise RuntimeError('assertions required')
import ctypes as ct,os,sys,json,shutil,argparse
from pathlib import Path
from time import monotonic
os.environ['KOUROVKA_NATIVE']='1'
import table_clauses as tc,avoid_search
from active_tables import parse
from mark_audit import table_file
from continuation_sieve import MIX,FOUR,HERE
from pysat.solvers import Solver
from word_oracle import encoded
from contact_search import dimacs
from trace_triples import certify
from bridge_check import check,mutations
avoid_search.learn=lambda v:None
lib=ct.CDLL(str(HERE/'.work'/('bridge.dll' if os.name=='nt' else 'bridge.so')))
I=ct.c_int; V=ct.c_void_p; P=ct.POINTER(I)
lib.bridge_init.argtypes=[I,ct.c_char_p];lib.bridge_init.restype=V
lib.bridge_free.argtypes=[V];lib.bridge_free.restype=None
lib.bridge_run.argtypes=[V,I,P,I,I,I,I,I,P]
def cases(sz):
    for l in (HERE/'continuation-audit.log').read_text().splitlines():
        if l.startswith("REMAINING "+''.join(map(str,sz))+" "):
            for z in l.split()[2].split(','):
                yield from range(int(z.split('-')[0]),int(z.split('-')[-1])+1)

def search(v,limit):
    ids=list(v.rel.values()); ws=list(v.rel.keys());n=len(ids)
    b=lib.bridge_init(n,encoded(ws));out=(I*5000)()
    idx={x:i for i,x in enumerate(ids)}
    tri=[]
    try:
        for it in range(limit+1):
            if not v.solver.solve():return tri,it
            if it==limit:return None,it
            pos=[idx[x] for x in v.solver.get_model() if x in idx]
            nums=(I*len(pos))(*pos)
            for wid,dep,vis,hits in [(7,4,50,14),(12,10,100,14),(18,25,400,14)]:
                k=lib.bridge_run(b,len(pos),nums,wid,dep,vis,hits,1000,out)
                if k:break
            if k<=0:return None,it
            for j in range(k):
                step=out[5*j:5*j+5]
                x,r,y,s,z=step
                if z==len(ids):
                    ids.append(v.pool.id());idx[ids[-1]]=z
                v.triangle(ids[x],ids[y],ids[z])
                tri.append(step)
    finally:
        lib.bridge_free(b)
        v.solver.delete()

def case(size,i,limit,folder,control=False,pivot=False):
    pair=parse(table_file(size).read_text().splitlines()[i])
    assert not tc.double_parallel(size,pair), 'conditional cases need separate coverage'
    inp,steps=tc.simplify(size,pair)
    if pivot:
        assert size==MIX and i==464
        inp=(*[[tc.replace(w,4,(-4,1,1)) for w in S] for S in inp[:3]],*inp[3:])
    v=tc.TableSearch()
    v.add_table(size,pair,inp)
    bn,bm=v.pool.top,len(v.cnf)
    tri,it=search(v,limit)
    if tri is None:return ('OPEN',it)
    w=folder/'steps.json';cnf=folder/'formula.cnf'
    w.write_bytes(json.dumps([steps,bn,bm,tri],separators=(',',':')).encode('ascii'))
    dimacs(cnf,v.pool.top,v.cnf)
    if control:mutations(size,i,cnf,w,pivot)
    row=check(size,i,cnf,w,pivot)
    n,m=row[:2]
    assert n==v.pool.top and m==len(v.cnf)
    with Solver(name='glucose4',bootstrap_with=v.cnf) as other:
        assert other.solve() is False
    checker=HERE/'.work'/('check_rup.exe' if os.name=='nt' else 'check_rup')
    hints=certify(cnf,folder,checker,n,m,stream=False)
    return ('PASS',it,*row[:5],hints,*row[5:])

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('size',choices=('354','444'))
    ap.add_argument('--limit',type=int,default=800)
    ap.add_argument('--start',type=int,default=0)
    ap.add_argument('--stop',type=int,default=2000)
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--pivot',action='store_true',help='change the fourth generator in 354 index 464')
    ap.add_argument('--replay',type=Path)
    ap.add_argument('--out',required=True,type=Path)
    args=ap.parse_args()
    assert os.environ.get('PYTHONHASHSEED')=='0' and shutil.which('cadical')
    size=MIX if args.size=='354' else FOUR
    folder=HERE/'.work'/args.out.stem
    folder.mkdir(parents=True,exist_ok=True)
    todo=set(cases(size))
    if size==FOUR:todo-={0,5}
    if args.pivot:
        assert size==MIX
        todo&={464}
    if args.ids: todo&=set(args.ids)
    if args.replay:
        expected={int(t.split()[1]):t for t in args.replay.read_text().splitlines() if t.startswith(args.size+' ') and t.split()[2]=='PASS'}
        assert expected and set(expected)<=todo
        todo=set(expected)
    start=monotonic();done=0
    with args.out.open('w',encoding='ascii',buffering=1,newline='\n') as log:
        for i in sorted(todo):
            if not args.start<=i<args.stop:continue
            row=case(size,i,args.limit,folder,control=done==0,pivot=args.pivot)
            line=' '.join(map(str,(args.size,i,*row)))
            if args.replay:assert line==expected.pop(i)
            if row[0]=='PASS':done+=1
            print(line,file=log)
            print(args.size,i,*row[:2],done,round(monotonic()-start,1),flush=True)
        if args.replay:assert not expected
        print('COMPLETE',args.size,done,'limit',args.limit,file=log)
if __name__=='__main__':main()
