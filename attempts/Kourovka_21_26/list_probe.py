if not __debug__:
    raise RuntimeError("assertions required")

from psl2_cells import PSL
from itertools import permutations
from collections import Counter
def good(q):
 g=PSL(q)
 parts={p:g.parts(p) for p in g.fac}
 print(q,[len(a) for a in parts.values()])
 for p,u,v in permutations(parts):
  m=Counter()
  b=Counter()
  for Y in parts[u]:
   for Z in parts[v]:
    ks=[]
    for x in parts[p][0]:
     ls=[]
     for y in Y:
      ds=sorted(((x&y&z).bit_count() for z in Z),reverse=True)
      ls.append(ds[2 if v==2 and q!=7 else 0 if v==2 else 1])
     ks.append(sorted(ls,reverse=True)[2 if u==2 and q!=7 else 0 if u==2 else 1])
    m[sorted(ks,reverse=True)[2 if p==2 and q!=7 else 0 if p==2 else 1]]+=1
  print((p,u,v),m,flush=True)
for q in [7,9,5]:good(q)
