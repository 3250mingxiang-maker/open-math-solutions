if not __debug__:
    raise RuntimeError("assertions required")

from itertools import permutations,product
from collections import Counter
G=[x for x in permutations(range(5)) if sum(a>b for j,b in enumerate(x) for a in x[:j])%2==0]
D={x:i for i,x in enumerate(G)}
M=[[D[tuple(x[j] for j in y)] for y in G] for x in G]
I=[r.index(0) for r in M]
def closure(B):
 s=[0]
 for a in s:
  for b in B:
   if M[a][b] not in s:s.append(M[a][b])
 return frozenset(s)
def left(G,S):
 return frozenset(M[x][y] for x in G for y in S)
def mask(S): return sum(1<<x for x in S)
def syls(p):
 h=next(closure([x]) for x in range(1,60) if len(closure([x]))==p) if p!=2 else closure([D[(1,0,3,2,4)],D[(2,3,0,1,4)]])
 return sorted({left(left([x],h),[I[x]]) for x in range(60)},key=sorted)
def parts(p):
 out=[]
 for L,R in product(syls(p),repeat=2):
  Cells={left(left(L,[x]),R) for x in range(60)}
  out.append([mask(C) for C in Cells if len(C)==len(L)*len(R)])
 return out
A,B,C=map(parts,(2,5,3))
print([len(x) for x in [A,B,C]])
print([len(x[0]) for x in [A,B,C]])
print(Counter((a&b).bit_count() for a in A[0] for Y in B for b in Y))
hist=Counter()
for a in A[0]:
 for Y in B:
  for b in Y:
   for Z in C:
    hist[sum(bool(a&b&c) for c in Z)] += 1
print(hist)
for U,V,W in [(A,B,C),(B,A,C),(A,C,B),(B,C,A),(C,A,B),(C,B,A)]:
 t=Counter()
 for Y in V:
  for Z in W:
   t[min(sum(sum(bool(a&b&c) for c in Z)>=(3 if W is A else 2) for b in Y) for a in U[0])] +=1
 print(len(U),len(V),len(W),t)
patterns=Counter()
for a in A[0]:
 for Y in B:
  for b in Y:
   for Z in C:
    patterns[tuple(sorted([(a&b&c).bit_count() for c in Z],reverse=True))]+=1
print(patterns)
