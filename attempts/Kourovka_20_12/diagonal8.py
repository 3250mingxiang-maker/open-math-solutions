"""First collision in a disjoint block of the last diagonal case."""
from parallel7 import *
from open13 import strengthen
@lru_cache(None)
def base():
 p,d,_=structure(13,[],'diagonal')
 strengthen(p,d)
 a,b,c=d
 assert a==[b'',b'e',b'j',b'jd'] and c==[b'',b'cg',b'a',b'cha']
 # anchor (0,1,2)
 L=Counter(clean(u+v+t) for u,v,t in product(a[:2],b,c[2:]))
 R=Counter(clean(u+v+t) for u,v,t in product(a[2:],b,c[:2]))
 assert L[b'ga']==1 and len(L)==len(R)==12
 return p,d,sorted({relator(w+inv(b'ga')) for w in L if w!=b'ga'}|{relator(w+inv(b'ga')) for w in R})
def problem(j):
 q,d,opts=base()
 p=Formula()
 p.rows=list(q.rows);p.words=q.words.copy();p.id=q.id.copy();p.count=q.count
 w=opts[j]
 rule=pivot(w);assert rule
 p.emit(p.eq(w,b''))
 # Remove duplicates arising from solving the single equation.
 compress(p,d,rule)
 return p,d,rule
def build13(j,record,unused):
 p,d,rule=problem(j)
 n,m,neg,joins,ex=record
 assert not neg
 p=verify_joins(p,[],record[:4])
 for C in ex:
  fresh=Formula()
  orig=base()[0]
  fresh.id=orig.id.copy();fresh.words=orig.words.copy()
  check_elimination(fresh,d,C)
  assert len(fresh.rows)==2
  p.emit(*fresh.rows[-1])
 return p,(13,2,n,m,len(joins),len(ex))
def cases():
 return [j for j,w in enumerate(base()[2]) if len({transform(pivot(w),b) for b in base()[1][1]})==4]
if __name__=='__main__':
 print('admissible anchor equations',[(j,base()[2][j]) for j in cases()])
