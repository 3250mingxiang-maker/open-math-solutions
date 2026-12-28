"""Generate group witnesses. Proof reconstruction uses check_six.py."""
from check_six import *
import round5_trial as r
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
import sys
def make(i,mode):
    pair=r.parse(r.br.table_file(FOUR).read_text().splitlines()[i])
    inp,steps=r.br.tc.simplify(FOUR,pair)
    if mode in ('fixed','other'):steps=[]
    p,data,nw=structure(i,steps,mode)
    v=r.Trial()
    v.solver.delete()
    v.cnf=p.rows;v.pool=IDPool(start_from=p.count+1)
    v.solver=Solver(name='cadical195',bootstrap_with=p.rows)
    v.rel={tuple(x-F for x in w):n for w,n in p.id.items()}
    v.args=[[tuple(x-F for x in w) for w in data[1]]] if i in DT else [[]]
    return v,steps
def main():
    mode=sys.argv[1]
    for i in map(int,sys.argv[3:]):
        t=monotonic()
        v,steps=make(i,mode)
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',i,mode,n,m0,len(v.rel),flush=True)
        tri,it=r.run(v,int(sys.argv[2]),True)
        if tri is not None:
            Path('.work/'+mode+'6-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,mode,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-t,3),flush=True)
if __name__=='__main__':main()

