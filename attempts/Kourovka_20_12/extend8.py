"""Follow-up checks of the parallel cases. Use at most three independent
single-core processes across discovery and proof checking."""
from branches8 import *
from types import SimpleNamespace
from pathlib import Path
from check_six import check_elimination
from fifth8 import problem5,cases5
import os

def getproblem(i,j):
 return problem5(j) if i==5 else problem8(i,j)

def remap(i,j):
 d=basic(i)[1]
 mode,w=(cases5() if i==5 else case8(i))[j]
 r={'column':(b'j',w),'row':(b'j',w),'col':(b'a',w),'inner':pivot(w),'many':None}[mode]
 return tuple([transform(r,u) for u in H] for H in d)

def rebuild8(j,rec,i):
 p,g=getproblem(i,j)
 n,m,neg,joins=rec[:4]
 assert len(rec) in (4,5)
 verify_joins(p,g,rec[:4])
 extra=rec[4] if len(rec)==5 else []
 d=remap(i,j)
 for c in extra:
  assert c[0]!='klein'
  if c[0]=='after':
   from after8 import check_after
   check_after(p,d,c)
  else:check_elimination(p,d,c)
 return p,(i,0,n,m,len(joins),len(neg)+len(extra))
def solve(i,j,limit,search):
 import pivot6_trial
 pivot6_trial.obstruction=lambda words:None
 fork=pivot6_trial.pivot
 if taskfile(i,j).with_suffix('.log').exists():return
 p,g=getproblem(i,j)
 A,B,C=remap(i,j)
 initial_ids=set(p.words)-{1}
 extra=[]
 def more(s,p,pos):
  ws=[tuple(c-F for c in p.words[t])for t in pos]
  v=SimpleNamespace(conflicts=extra,sets=[A+B,B+C],ind=f'ext8-{i}-{j}',basecount=len(pos),add=lambda *l:s.add_clause(list(l)))
  if not fork(v,ws,pos,range(len(pos)),len(extra)):
   import after8
   rec=after8.discover(p,(A,B,C),pos)
   if rec is None:return False
   fresh=Formula()
   fresh.words=p.words
   after8.check_after(fresh,(A,B,C),rec)
   s.add_clause(list(fresh.rows[-1]))
   extra.append(rec)
   print('AFTER',i,j,len(extra),rec[-1],flush=True)
  assert extra[-1][0]!='klein'
  return True
 if i==5 and j in (1,3):
  def quick(s,p,pos):
   import after8
   rec=after8.discover(p,(A,B,C),[k for k in pos if k in initial_ids])
   if rec is None:return False
   fresh=Formula();fresh.words=p.words
   after8.check_after(fresh,(A,B,C),rec)
   s.add_clause(list(fresh.rows[-1]))
   extra.append(rec)
   print('QUICK',i,j,len(extra),rec[-1],flush=True)
   return True
  more.quick=quick
  def early(s,p,pos):
   orig={k:p.words[k] for k in pos if k in initial_ids}
   def find(ws,pivots,letters):
    if not letters:
     hit=False
     for k,w in ws.items():
      if w and len(w)<=18 and reject(w,g):
       c=[pivots,0,k]
       # Side 0 contains all the generators of the compressed middle.
       fresh=Formula();fresh.words=p.words
       check_elimination(fresh,(A,B,C),c)
       s.add_clause(list(fresh.rows[-1]))
       extra.append(c)
       hit=True
     return hit
    choices=[]
    for k,u in ws.items():
     if len(u)>14:continue
     for h in letters:
      a=bytes([F+h])
      if (u+inv(u)).count(a)==1:
       l,r=(u if a in u else inv(u)).split(a)
       choices.append((len(u),k,h,(a,inv(r+l))))
    for _,k,h,rule in sorted(choices)[:6]:
     rem={t:z for t,w in ws.items() if t!=k and (z:=relator(transform(rule,w)))}
     if find(rem,pivots+[[k,h]],letters-{h}):return True
    return False
   return find(orig,[],{4,5})
  more.early=early
 f=taskfile(i,j)
 if not f.exists():
  prefix=None
  if os.environ.get('RESUME_8')=='1' and f.with_suffix('.part').exists():
   prefix=json.loads(f.with_suffix('.part').read_text())
   p,_=rebuild8(j,prefix,i)
   extra=prefix[4].copy()
   print('RESUME',i,j,len(prefix[3]),len(extra),flush=True)
  def merged(r):
   if prefix is None:return r
   n,m,neg,joins=prefix[:4]
   return [n,m,list(dict.fromkeys(neg+r[2])),joins+r[3]]
  def partial(r):
   f.with_suffix('.part').write_text(json.dumps(merged(r)+[extra],separators=(',',':')),encoding='ascii')
  r=search(p,g,limit,f'ex{i}-{j}',more=more,checkpoint=partial)
  if r is None:return
  f.write_text(json.dumps(merged(r)+([extra] if extra else []),separators=(',',':')),encoding='ascii')
 d=Path(f'.work/ex8run{os.getpid()}');d.mkdir(exist_ok=True)
 line=certify(j,f.read_bytes(),i,d,rebuild8)
 f.with_suffix('.log').write_text(line+'\n',encoding='ascii')
 print(line,flush=True)
if __name__=='__main__':
 from discover7 import search
 if os.environ.get('RESUME_8')=='1':
  os.environ.setdefault('BACKEND_8','cadical195')
  from speed8 import search
 import traceback
 i,limit,*rest=map(int,sys.argv[1:])
 for j in rest or range(len(cases5() if i==5 else case8(i))):
  try:solve(i,j,limit,search)
  except Exception:traceback.print_exc()
