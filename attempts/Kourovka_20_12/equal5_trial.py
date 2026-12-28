from round5_trial import *
from time import monotonic
import sys
for i in map(int,sys.argv[2:]):
    t=monotonic()
    pair=parse(br.table_file(FOUR).read_text().splitlines()[i])
    inp,steps=br.tc.simplify(FOUR,pair)
    assert len(pair[1])==3
    v=Trial()
    v.start(FOUR,inp,pair)
    v.trans();v.args=[inp[1]]
    print('MAIN',i,len(v.rel),v.args,flush=True)
    n,m0=v.pool.top,len(v.cnf)
    tri,it=run(v,int(sys.argv[1]),True)
    if tri is not None:
        Path('.work/equal5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
    print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-t,3),flush=True)
