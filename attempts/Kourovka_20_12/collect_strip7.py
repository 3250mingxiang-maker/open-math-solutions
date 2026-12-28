from strips7 import *
from check_forks import certify
import hashlib
def name1(mode,w):
 return 's7-1-'+mode+'-'+(w.decode() or 'none')
def check1(j,record,unused):
 mode,w=cases1()[j]
 n,m,neg,joins=record[1]
 return verify7(1,mode,w,record),(1,0,n,m,len(joins),len(neg))
def collect1(js,tag):
 d=Path('.work/proof7strip'+tag)
 d.mkdir(exist_ok=True)
 for j in js:
  mode,w=cases1()[j]
  f=Path('.work/'+name1(mode,w)+'.json')
  if not f.exists():
   print('not yet available',j,f,flush=True);continue
  raw=f.read_bytes()
  log=f.with_suffix('.log')
  if log.exists() and log.read_text().strip().endswith(hashlib.sha256(raw).hexdigest()):continue
  t=time.monotonic()
  line=certify(j,raw,None,d,check1)
  print(line,round(time.monotonic()-t,2),flush=True)
  log.write_text(line+'\n',encoding='ascii')
if __name__=='__main__':
 a,b=map(int,sys.argv[1:3]);collect1(range(a,b),str(a))
