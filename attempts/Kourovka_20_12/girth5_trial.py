"""Run the girth strengthened formulas after the first 28 exclusions."""
from tree5_trial import *
from check_connect5 import residual as final_indices

if __name__=='__main__':
    mf.PENDING=set(final_indices())
    print('reduced',sorted(mf.PENDING))
    for i in map(int,sys.argv[3:]):
        u=monotonic()
        v,steps=prepare(i,int(sys.argv[2]))
        steps[0]='girth'
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',i,steps,v.allowed,n,m0,flush=True)
        tri,it=run(v,int(sys.argv[1]),True,True)
        if tri is not None:
            Path('.work/girth5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
