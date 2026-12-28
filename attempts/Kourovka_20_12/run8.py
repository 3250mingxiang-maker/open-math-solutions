from branches8 import *
from discover7 import search
from time import monotonic
import os
def work(i,j,limit,func=search,cert=True):
 f=taskfile(i,j);log=f.with_suffix('.log')
 label=f'{i}-{j}'
 if log.exists(): return
 if not f.exists():
  p,g=problem8(i,j)
  r=func(p,g,limit,label)
  if r is None:return
  f.write_text(json.dumps(r,separators=(',',':')),encoding='ascii')
 if cert:
  d=Path('.work')/('recheck8-'+str(os.getpid())); d.mkdir(exist_ok=True)
  line=certify(j,f.read_bytes(),i,d,check8)
  log.write_text(line+'\n',encoding='ascii')
  print('CHECK',line[:75],flush=True)
if __name__=='__main__':
 i,limit,*rest=map(int,sys.argv[1:])
 for j in rest or range(len(case8(i))):work(i,j,limit)
