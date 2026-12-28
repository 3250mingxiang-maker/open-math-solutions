from diagonal8 import *
from discover7 import search
from pivot6_trial import pivot as fork
from types import SimpleNamespace
import os
def work(j,limit,solver=search):
 p,d,rule=problem(j)
 A,B,C=d
 extra=[]
 q=base()[0]
 path=Path(f'.work/dg8-{j}.json')
 if path.with_suffix('.log').exists():return
 def more(s,p,small):
  pos=[i for i in s.get_model() if i in q.words and i!=1]
  ws=[tuple(c-F for c in q.words[t])for t in pos]
  v=SimpleNamespace(conflicts=extra,sets=[A+B,B+C],ind=f'dg8-{j}',basecount=len(pos),add=lambda *l:s.add_clause(list(l)))
  return fork(v,ws,pos,range(len(pos)),len(extra))
 if not path.exists():
  r=solver(p,frozenset(),limit,f'dg8-{j}',more=more)
  if r is None:return
  path.write_text(json.dumps(r+[extra],separators=(',',':')),encoding='ascii')
 d=Path(f'.work/dg8run{os.getpid()}');d.mkdir(exist_ok=True)
 line=certify(j,path.read_bytes(),None,d,build13)
 path.with_suffix('.log').write_text(line+'\n',encoding='ascii')
 print(line,flush=True)
if __name__=='__main__':
 for j in list(map(int,sys.argv[2:])) or cases():work(j,int(sys.argv[1]))
