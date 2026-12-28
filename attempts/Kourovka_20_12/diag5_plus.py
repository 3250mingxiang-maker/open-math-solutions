from diag5_trial import *
import sys
for i in map(int,sys.argv[2:]):
    t=monotonic()
    v,steps=main(i)
    pair=parse(br.table_file(FOUR).read_text().splitlines()[i])
    v.args=[br.tc.simplify(FOUR,pair)[0][1]]
    print('CASE',i,len(v.rel),v.args,flush=True)
    n,m0=v.pool.top,len(v.cnf)
    tri,it=run(v,int(sys.argv[1]),True)
    if tri is not None:
        Path('.work/diag5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
    print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-t,3),flush=True)
