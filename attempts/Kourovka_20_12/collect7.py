from parallel7 import *
import hashlib,subprocess
from check_forks import certify
def check0(j,blob,unused):
 p=verify0(j,blob)
 n,m,neg,joins=blob
 return p,(0,0,n,m,len(joins),len(neg))
def collect0(js):
 d=Path('.work/proof7a')
 d.mkdir(exist_ok=True)
 for j in js:
  f=Path('.work/p7-%d.json'%j)
  if not f.exists():continue
  raw=f.read_bytes()
  log=f.with_suffix('.log')
  if log.exists() and log.read_text().strip().endswith(hashlib.sha256(raw).hexdigest()):continue
  t=time.monotonic()
  line=certify(j,raw,None,d,check0)
  print(line,round(time.monotonic()-t,2),flush=True)
  log.write_text(line+'\n',encoding='ascii')
if __name__=='__main__':collect0(list(map(int,sys.argv[1:])) or range(25))

