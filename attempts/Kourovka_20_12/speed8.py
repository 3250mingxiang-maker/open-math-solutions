"""Search only. The checker reconstructs words independently."""
from parallel7 import *
from bridge_search import lib,I,encoded
from pysat.solvers import Solver
from time import monotonic
def search(p,gens,limit,label,more=None,checkpoint=None):
 initial=p.count,len(p.rows)
 neg=[];joins=[]
 q=list(p.words); ws=list(p.words.values()); name={a:h for h,a in enumerate(q)}
 base=len(q)
 s=Solver(name=os.environ.get('BACKEND_8','m22'),bootstrap_with=p.rows)
 b=lib.bridge_init(base,encoded([tuple(x-F for x in w) for w in ws]));out=(I*5000)()
 tic=monotonic()
 def guard(h,v):
  if len(v)<=18 and reject(v,gens):neg.append(h);s.add_clause([-h])
 for h,v in p.words.items():guard(h,v)
 def snap():return [*initial,neg,joins]
 try:
  for it in range(limit+1):
   if not s.solve():
    print('DONE',label,it,len(joins),len(neg),round(monotonic()-tic,2),flush=True)
    return snap()
   pos=[name[h] for h in s.get_model() if h in name]
   if it==limit or it%1000==0:
    print('STEP' if it<limit else 'LIMIT',label,it,len(joins),len(ws),len(pos),len(neg),round(monotonic()-tic,2),flush=True)
    if checkpoint and it:checkpoint(snap())
   if it==limit:return
   nums=(I*len(pos))(*pos)
   for wid,dep,vis,hits in [(7,4,50,14),(12,10,100,14),(18,25,400,14),(24,30,800,14)]:
    if wid==12 and more and getattr(more,'early',None) and more.early(s,p,[q[h] for h in pos if 0<h<base]):
     k=-2
     break
    if wid==24 and more and getattr(more,'quick',None) and more.quick(s,p,[q[h] for h in pos if 0<h<base]):
     k=-2
     break
    k=lib.bridge_run(b,len(pos),nums,wid,dep,vis,hits,1000,out)
    if k:break
   if k==-2:continue
   if not k:
    if more and more(s,p,[q[h] for h in pos if 0<h<base]):continue
    print('STALL',label,it,[ws[h].decode() for h in pos if h<base],flush=True)
    if checkpoint:checkpoint(snap())
    return
   assert k>0
   for t in range(k):
    v=out[5*t:5*t+5]
    x,a,y,c,z=v
    if z==len(q):
     w=relator(rotate(ws[x],a)+inv(rotate(ws[y],c)))
     r=p.eq(w,b'')
     assert r not in name;name[r]=z;q.append(r);ws.append(w);guard(r,w)
    A,B,C=q[x],q[y],q[z]
    s.add_clause([-A,-B,C]);s.add_clause([-A,-C,B]);s.add_clause([-B,-C,A]);joins.append(v)
 finally:
  s.delete();lib.bridge_free(b)
if __name__=='__main__':
 from run8 import work
 from branches8 import case8
 i,limit,*rest=map(int,sys.argv[1:])
 for j in rest or range(len(case8(i))):work(i,j,limit,func=search)
