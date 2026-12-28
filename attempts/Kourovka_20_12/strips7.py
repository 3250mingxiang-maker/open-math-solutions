from parallel7 import *
def data7(i):
 A,B,C=evaluate(FOUR,catalogue(FOUR)[i],[])
 E=A[:2]; Q=[C[:2],[clean(w+b'k') for w in C[2:]]]
 assert A==[b'',b'e',b'j',b'je'] and Q[0][0]==Q[1][0]==b''
 P=sorted({clean(a+b) for a,b in product(E,B)})
 R=[sorted({clean(b+c) for b,c in product(B,L)}) for L in Q]
 S=[sorted({clean(a+q) for a,q in product(E,L)}) for L in R]
 H=[{relator(t+inv(v)) for t,v in combinations(L,2)} for L in S]
 def dropped(w):
  r=pivot(w)
  return len({transform(r,x) for x in B})<4
 I=[{w for w in T if pivot(w) and not dropped(w)} for T in H]
 X={clean(q+inv(t)) for q,t in product(P,repeat=2)}-{b''}
 X={w for w in X if w not in P and inv(w) not in P and clean(w+b'g')!=clean(b'g'+w)}
 assert all(inv(w) in X for w in X)
 Y={clean(inv(q)+t) for t,q in product(*R)}
 marks=[B[int(k[0])] for k in catalogue(FOUR)[i][1]]
 Y={z for z in Y if clean(marks[0]+inv(z)) not in R[1] and clean(marks[1]+z) not in R[0] and
     len(set(Q[0]+[clean(h+z) for h in Q[1]]))==4}
 return A,B,C,Q,R,S,H,I,sorted(X),sorted(Y)
if __name__=='__main__':
 for i in range(6):
  A,B,C,Q,R,S,H,I,X,Y=data7(i)
  print(i,len(H[0]),len(H[1]),len(I[0]),len(I[1]),len(I[0]|I[1]),len(X),len(Y),[sorted(t for t in L if not pivot(t)) for L in H])
def noprefix(p,i,data):
 A,B,C=data;P,Q=catalogue(FOUR)[i]
 for U,V,W,mark in ((A,B,C,P),([inv(c) for c in C],[inv(b) for b in B],[inv(a) for a in A],Q)):
  table=[clean(a+b) for a,b in product(U,V)]
  assert sorted(Counter(table).values())==[1]*12+[2]*2
  for a,b in combinations(sorted(set(table)),2):p.emit(-p.eq(a,b))
  for j,edge in enumerate(mark):
   g=table[8*j+int(edge[0])]
   assert table.count(g)==2
   opts=[p.yes(sorted({-p.eq(g+c,r+t) for r,t in product(table,W) if t!=c})) for c in W]
   p.twice(opts)
def build7(i,mode,cond=b'',exclude=()):
 p,data=copybase(i)
 A,B,C=data
 rule=None
 if mode in ('bare','link'):
  noprefix(p,i,data)
  if mode=='link':
   rule=b'a',cond
   p.emit(p.eq(b'a',cond))
 elif mode=='inner':
  rule=pivot(cond)
  assert rule
  p.emit(p.eq(cond,b''))
 elif mode=='row':
  rule=b'j',cond
  p.emit(p.eq(b'j',cond))
 elif mode=='col':
  for a,h,b,l in product(range(2),range(2,4),K,K):
   p.emit(-p.eq(A[a]+B[b],A[h]+B[l]))
  rule=b'a',cond
  p.emit(p.eq(b'a',cond))
 else:raise ValueError
 for w in exclude:p.emit(-p.eq(w,b''))
 if mode in ('row','col','bare','link'):
  a,b,c,Q,R,S,H,I,X,Y=data7(i)
  for h in sorted(I[0]|I[1]):p.emit(-p.eq(h,b''))
 return p,compress(p,data,rule)
def verify7(i,mode,cond,record):
 exclude,payload=record
 assert exclude==[]
 p,gens=build7(i,mode,cond)
 return verify_joins(p,gens,payload)
def cases1():
 a,b,c,Q,R,S,H,I,X,Y=data7(1)
 assert Q==[[b'',b'd'],[b'',b'c']]
 def swap(w):return w.translate(bytes.maketrans(b'hidc',b'ihcd'))
 assert len(I[0])==19 and {relator(swap(w)) for w in I[0]}==I[1]
 assert set(map(swap,X))==set(X)==set(map(inv,X))
 assert set(inv(swap(w)) for w in Y)==set(Y)
 row=sorted(set(min(w,inv(w),swap(w),inv(swap(w))) for w in X))
 col=sorted(set(min(w,inv(swap(w))) for w in Y))
 assert (len(I[0]),len(row),len(col))==(19,7,15)
 return [('inner',w) for w in sorted(I[0])]+[('row',w) for w in row]+[('col',w) for w in col]+[('link',w) for w in links1()]

def links1():
 A,B,C,Q,R,S,H,I,X,Y=data7(1)
 layers=[]
 for f in Q:
  lifts=defaultdict(list)
  for j,b,c in product(range(2),B,f):lifts[clean(A[j]+b+c)].append(j)
  layers.append({p:js[0] for p,js in lifts.items() if len(js)==1})
 M,N=layers
 both=[{clean(inv(t)+s) for s,t in product(M,N) if M[s]==j and N[t]!=j} for j in (0,1)]
 sw=bytes.maketrans(b'hidc',b'ihcd')
 assert {inv(t).translate(sw) for t in both[0]}==both[1] and len(both[0]|both[1])==40
 return sorted(both[0])
