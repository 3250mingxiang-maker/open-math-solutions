from six_trial import *
from chars6 import initial
def test(i,limit,N=1500):
    t=monotonic()
    pair=r.parse(r.br.table_file(FOUR).read_text().splitlines()[i])
    inp,steps=r.br.tc.simplify(FOUR,pair)
    p,num,nw=initial(i,steps,limit,opts)
    print('CASE',i,num,p.count,len(p.rows),round(monotonic()-t,2),flush=True)
    v=r.Trial();v.solver.delete()
    v.cnf=p.rows;v.pool=IDPool(start_from=p.count+1)
    v.solver=Solver(name='cadical195',bootstrap_with=p.rows)
    v.rel={tuple(x-F for x in w):n for w,n in p.id.items()}
    v.args=[[]]
    n,m=v.pool.top,len(v.cnf)
    tri,it=r.run(v,N,False)
    if tri is not None:
        Path('.work/char'+str(limit)+'-'+str(i)+'.json').write_text(json.dumps([steps,n,m,v.barred,tri],separators=(',',':')))
    print('DONE' if tri is not None else 'OPEN',i,num,it,round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    L=int(sys.argv[1])
    assert L>=19
    opts=[tuple(map(int,l.split())) for l in Path('characters6.txt').read_text().splitlines() if int(l.split()[1])>=L]
    for i in map(int,sys.argv[2:]):test(i,L)

