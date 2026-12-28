from strips7 import *
from discover7 import search
def work(i,mode,c,limit,exclude=()):
 tag='%d-%s-%s'%(i,mode,c.decode() or 'none')
 f=Path('.work/s7-'+tag+'.json')
 if f.exists():return
 p,g=build7(i,mode,c,exclude)
 def snap(t):Path('.work/s7in-'+tag+'.json').write_text(json.dumps([list(map(bytes.decode,exclude)),t],separators=(',',':')))
 res=search(p,g,limit,tag,checkpoint=snap)
 if res is not None:f.write_text(json.dumps([list(map(bytes.decode,exclude)),res],separators=(',',':')))
if __name__=='__main__':
 mode=sys.argv[1]
 for i in map(int,sys.argv[3:]):
  A,B,C,Q,R,S,H,I,X,Y=data7(i)
  if mode=='bare':L=[b'']
  if mode=='inner':L=sorted(I[0])
  if mode=='row':L=[w for w in X if w<inv(w)]
  if mode=='col':L=Y
  for c in L:work(i,mode,c,int(sys.argv[2]))
