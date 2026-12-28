"""Repeated disjoint pairs at both cuts. Certify contacts in one column."""
from branches8 import *
from collections import deque

def exchange(w,m):
 return clean(b''.join(m[c-F-1] if c>F else inv(m[F-c-1]) for c in w))
flip1=(b'e',b'eh',b'ei')
flip2=(b'g',b'i',b'h')
reverse=(b'ch',b'h',b'eh')
def orbits(xs,actions):
 todo=set(xs)
 parts=[]
 while todo:
  t=min(todo)
  seen=set([t])
  queue=deque([t])
  while queue:
   s=queue.popleft()
   for act in actions:
    r=act(s)
    if r not in seen:
     assert r in todo,(r,t,s)
     seen.add(r)
     queue.append(r)
  todo-=seen
  parts.append(seen)
 return parts
@lru_cache(None)
def cover5():
 A,B,C,Q,R,S,H,I,X,Y=data7(5)
 assert H[0]==H[1] and len(I[0])==20 and all(pivot(w) for w in H[0])
 assert A==[b'',b'e',b'j',b'je'] and C==[b'',b'ch',b'a',b'cha']
 P={clean(a+b) for a,b in product(A[:2],B)}
 T={clean(p+b'ch') for p in P}
 assert len(P)==len(T)==7 and len(P&T)==2
 forbidden={clean(p+inv(q)) for p,q in product(P,repeat=2)}
 Z={clean(a+inv(b)) for a,b in product(P-T,T-P)}
 Z=(Z|set(map(inv,Z)))-forbidden
 Z={w for w in Z if clean(w+b'g')!=clean(b'g'+w)}
 aa=[lambda w:exchange(w,flip1),lambda w:exchange(w,flip2)]
 inner=orbits(I[0],[lambda w,f=f:relator(exchange(w,f)) for f in (flip1,flip2,reverse)])
 row=orbits(X,aa+[inv])
 column=orbits(Z,aa+[inv])
 return inner,row,column
def cases5():
 return [(mode,min(o))for mode,part in zip(('inner','row','column'),cover5())for o in part]
def problem5(j):
 m,w=cases5()[j]
 if m!='column':return build7(5,m,w)
 p,d=copybase(5)
 noprefix(p,5,d)
 for u in sorted(data7(5)[7][0]):p.emit(-p.eq(u,b''))
 p.emit(p.eq(b'j',w))
 return p,compress(p,d,(b'j',w))
if __name__=='__main__':
 for L in cover5():print(len(L),sum(map(len,L)),[len(q)for q in L])
 print(cases5())
