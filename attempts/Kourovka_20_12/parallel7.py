"""Parallel sides, index zero. Work in the five free symbols g,h,i,j,k of check_six."""
if not __debug__:raise RuntimeError("assertions required")
from check_six import *
from check_forks import amenable_word, emit_dimacs
from prior_audit import pivot
from functools import lru_cache
from bridge_check import rotate
from itertools import combinations,product
from collections import defaultdict
import os,sys,time
@lru_cache(None)
def classes0():
 A,B,C=evaluate(FOUR,catalogue(FOUR)[0],[])
 assert A==[b'',b'e',b'j',b'je'] and C==[b'',b'd',b'a',b'da']
 assert B==[b'',b'g',b'h',b'i']
 E=A[:2];H=C[:2]
 P={clean(a+b) for a,b in product(E,B)}
 S={clean(q+c) for q,c in product(P,H)}
 # all local equalities
 local={relator(q+inv(t)) for q,t in combinations(S,2)}
 assert len(S)==12 and len(local)==26
 swap=bytes.maketrans(b'egdh',b'dheg')
 def reflect(q):return relator(q[::-1].translate(swap))
 def drop(q):
  rule=pivot(q)
  if not rule:return False
  x,t=rule
  return len({clean(w.replace(x,t).replace(inv(x),inv(t))) for w in B})<4
 short=local-{w for w in local if drop(w)}
 nop={w for w in short if not pivot(w)}
 assert nop=={b'ddgg'} and len(short)==20
 front={w for w in short-nop}
 assert set(map(reflect,front))==front
 split={min(w,reflect(w)) for w in front}
 assert len(split)==12
 # binary row contacts across the two blocks. Base marks may have no third lift.
 wset=set()
 for q,t in product(P,repeat=2):
  w=clean(q+inv(t))
  if w in P or inv(w) in P:continue
  if len(set(E+[clean(w+u) for u in E]))!=4:continue
  if clean(w+B[1])==clean(B[1]+w):continue
  wset.add(w)
 assert {inv(w) for w in wset}==wset
 reps={min(w,inv(w)) for w in wset}
 return sorted(split),sorted(reps),sorted(front),sorted(wset)
def transform(s,v):
 if not s:return v
 x,t=s
 return clean(v.replace(x,t).replace(inv(x),inv(t)))
def key0(branch):
 I,R,_,_=classes0()
 return 'u'+str(branch) if branch<len(I) else 'r'+str(branch-len(I)) if branch<len(I)+len(R) else 's'
@lru_cache(None)
def basic(i):
 p,d,_=structure(i,[],'twice')
 A,B,C=d
 across=[set(),set(),set()]
 for a,b,c,h,l,f in product(K,repeat=6):
  code=2*int(a//2!=h//2)+int(c//2!=f//2)
  if code:across[code-1].add(p.eq(A[a]+B[b]+C[c],A[h]+B[l]+C[f]))
 # Both row blocks and both column blocks have a contact across their partition.
 v,h,dg=across
 p.emit(*sorted(v|dg));p.emit(*sorted(h|dg))
 if i!=13:p.emit(*sorted(v|h))
 return p,d
def copybase(i):
 p,d=basic(i)
 q=Formula()
 q.rows=list(p.rows);q.count=p.count;q.words=p.words.copy();q.id=p.id.copy()
 return q,d
def context0(branch):
 p,data=copybase(0)
 I,R,prior,ws=classes0()
 A,B,C=data
 if branch<len(I):
  h=I[branch]
  rule=pivot(h)
  assert rule
  p.emit(p.eq(h,b''))
 else:
  for h in prior:p.emit(-p.eq(h,b''))
  j=branch-len(I)
  if j<len(R):
   w=R[j]
   rule=b'j',w
   p.emit(p.eq(b'j',w))
  else:
   assert j==len(R)
   rule=None
   p.emit(p.eq(b'ddgg',b''))
   for U,V in ((A,B),([inv(c) for c in C],[inv(b) for b in B])):
    for a,h,b,l in product(range(2),range(2,4),K,K):
     p.emit(-p.eq(U[a]+V[b],U[h]+V[l]))
   # With only the two marked labels repeated at either cut, each needs two partners.
   for U,V,W in ((A,B,C),([inv(c) for c in C],[inv(b) for b in B],[inv(a) for a in A])):
    for q in (U[0],U[2]):
     opts=[p.yes(sorted({-p.eq(q+c,a+b+t) for a,b,t in product(U,V,W) if t!=c})) for c in W]
     p.twice(opts)
 return p,data,rule
def compress(p,data,rule):
 words={}
 for k,w in list(p.words.items()):
  v=relator(transform(rule,w))
  if v in words:
   j=words[v]
   p.emit(-k,j);p.emit(k,-j)
  else:words[v]=k
 p.id=words;p.words={k:v for v,k in words.items()}
 middle=[transform(rule,w) for w in data[1]]
 assert b'' in middle and len(set(middle))==4
 gens=frozenset(abs(x-F) for w in middle for x in w)
 assert len(gens) in (2,3)
 return gens
@lru_cache(150000)
def reject(w,gens):
 return bool(w and len(gens)==2 and all(abs(x-F) in gens for x in w) and amenable_word(w,set(gens)))
def build0(j):
 p,d,r=context0(j)
 return p,compress(p,d,r)
def verify0(branch,payload):
 p,gens=build0(branch)
 return verify_joins(p,gens,payload)
def verify_joins(p,gens,payload):
 n,m,neg,joins=payload
 assert (p.count,len(p.rows))==(n,m)
 ids=list(p.words)
 for a,u,b,v,z in joins:
  assert all(type(t) is int for t in (a,u,b,v,z)) and 0<a<len(ids) and 0<b<len(ids)
  w=relator(rotate(p.words[ids[a]],u)+inv(rotate(p.words[ids[b]],v)))
  assert w and 0<z<=len(ids)
  if z==len(ids):
   assert w not in p.id
   ids.append(p.eq(w,b''))
  assert p.words[ids[z]]==w
  p.tri(ids[a],ids[b],ids[z])
 assert len(neg)==len(set(neg))
 for q in neg:
  assert type(q) is int and q in p.words and reject(p.words[q],gens)
  p.emit(-q)
 return p
if __name__=='__main__':
 print(classes0())
 for j in range(sum(map(len,classes0()[:2]))+1):
  p,g=build0(j)
  print(j,key0(j),len(p.words),p.count,len(p.rows),len(g))
