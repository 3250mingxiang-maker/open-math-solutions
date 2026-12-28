from six_trial import *
from row_basis6 import reject
from functools import lru_cache
import sys
mode=sys.argv[1]
for i in map(int,sys.argv[3:]):
    start=monotonic()
    v,steps=make(i,mode)
    n,m=v.pool.top,len(v.cnf)
    print('CASE',mode,i,len(v.rel),n,m,flush=True)
    @lru_cache(None)
    def stop(w):
        return reject(bytes(x+F for x in w),i)
    tri,it=r.run(v,int(sys.argv[2]),True,additional=stop if mode=='fixed' else None)
    if tri is not None:
        Path('.work/'+mode+'6-'+str(i)+'.json').write_text(json.dumps([steps,n,m,v.barred,tri],separators=(',',':')))
    print('DONE' if tri is not None else 'OPEN',mode,i,it,len(v.cnf),len(v.barred),round(monotonic()-start,2),flush=True)
