from six_trial import *
def run(k,j,l):
    mode='s94';i=94
    ind=str(k)+str(j)+str(l)
    steps=[k,j,l];t=monotonic()
    p,data,nw=structure(94,steps,mode)
    v=r.Trial();v.solver.delete()
    v.cnf=p.rows;v.pool=IDPool(start_from=p.count+1)
    v.solver=Solver(name='cadical195',bootstrap_with=p.rows)
    v.rel={tuple(x-F for x in w):n for w,n in p.id.items()}
    v.args=[[tuple(x-F for x in w) for w in data[1]]]
    n,m=v.pool.top,len(v.cnf)
    print('CASE',ind,nw,n,m,flush=True)
    tri,it=r.run(v,4000,False)
    if tri is not None:
        payload=json.dumps([steps,n,m,v.barred,tri],separators=(',',':')).encode()
        Path('.work/s94-'+ind+'.json').write_bytes(payload)
        d=Path('.work/run94');d.mkdir(exist_ok=True)
        line=certify(94,payload,mode,d,rebuild)
        (d/(ind+'.log')).write_text(line+'\n')
        print(ind,line,flush=True)
    print('DONE' if tri is not None else 'OPEN',ind,it,round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    X,Y=catalogue(FOUR)[94]
    for k,j,l in product(range(3),K,K):
        if j!=l and (k,j) not in sum(tagged(T,Y),()):run(k,j,l)
