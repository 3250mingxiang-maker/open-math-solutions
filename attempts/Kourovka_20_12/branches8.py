"""The first two binary contacts, local substitutions and the global four-merger test."""
from cover8 import *
from parallel7 import copybase,compress
from check_forks import certify
from pathlib import Path
from functools import lru_cache
@lru_cache(None)
def case8(i):
 return spec(i)+[('many',b'')]
def at_least(p,li,n):
 # counter over the initial segment, with equivalences
 row=[1]+[-1]*n
 for u in li:
  row=[1]+[p.any([row[k],p.yes([row[k-1],u])]) for k in range(1,n+1)]
 p.emit(row[-1])
def problem8(i,j):
 mode,w=case8(i)[j]
 if mode!='many':
  p,g=build7(i,mode,w)
  return p,g
 p,d=copybase(i);noprefix(p,i,d)
 a,b,c,Q,R,S,H,I,X,Y=data7(i)
 for u in sorted(I[0]|I[1]):p.emit(-p.eq(u,b''))
 # Require no inner elimination in either local coordinate system.
 for u in sorted({relator(invol(i,t)) for t in I[0]}):p.emit(-p.eq(u,b''))
 effects=events(i)
 ls=[p.eq(t,b'') for t in effects]
 at_least(p,ls,4)
 for (v,a),(w,b) in combinations(zip(ls,opportunities(i)),2):
  if set(a)&set(b):p.emit(-v,-w)
 return p,compress(p,d,None)
def check8(j,r,i):
 p,g=problem8(i,j)
 return verify_joins(p,g,r),(i,0,r[0],r[1],len(r[3]),len(r[2]))
def taskfile(i,j):
 return Path('.work')/f'r8-{i}-{j}.json'
if __name__=='__main__':
 for i in (2,3):
  j=len(case8(i))-1
  p,g=problem8(i,j)
  print(i,j,len(p.words),len(p.rows),g)
