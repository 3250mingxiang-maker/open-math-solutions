"""Split the remaining 94 branch using the spare-row cell (0,3,3)."""
from six_trial import *
from row_basis6 import reject,row_basis
from check_forks import amenable_word
from functools import lru_cache
def needed():
    A,B,C=row_basis(94)
    uniq={}
    for a,j,k in product(K,repeat=3):
        t=clean(A[a]+B[j]+C[k])
        if (a,j,k)==(0,3,3):continue
        if a<2 and k==3:
            assert amenable_word(relator(inv(B[3]+C[3])+t),{1,2})
            continue
        uniq.setdefault(t,[a,j,k])
    return list(uniq.values())
@lru_cache(None)
def guard(w):return reject(bytes(F+t for t in w),94)
def launch(steps,limit=10500,folder='f94'):
    tag=''.join(map(str,steps))
    d=Path('.work')/folder;d.mkdir(exist_ok=True)
    if (d/(tag+'.log')).exists():return
    p,data,nw=structure(94,steps,'f94')
    v=r.Trial();v.solver.delete()
    v.cnf=p.rows;v.pool=IDPool(start_from=p.count+1)
    v.solver=Solver(name='cadical195',bootstrap_with=p.rows)
    v.rel={tuple(x-F for x in w):n for w,n in p.id.items()}
    v.args=[[tuple(x-F for x in w) for w in data[1]]]
    n,m=v.pool.top,len(v.cnf);start=monotonic()
    print('CASE',tag,nw,n,m,flush=True)
    tri,it=r.run(v,limit,True,additional=guard)
    if tri is not None:
        payload=json.dumps([steps,n,m,v.barred,tri],separators=(',',':')).encode()
        (d/(tag+'.json')).write_bytes(payload)
        line=certify(94,payload,'f94',d,rebuild)
        (d/(tag+'.log')).write_text(line+'\n')
        print(tag,line,flush=True)
    print('DONE' if tri is not None else 'OPEN',tag,it,round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    print(needed())
    for p in needed():
        if len(sys.argv)==1 or ''.join(map(str,p)) in sys.argv[1:]:launch(p)
