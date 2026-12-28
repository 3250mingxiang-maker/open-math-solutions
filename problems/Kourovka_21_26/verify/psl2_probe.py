if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as Q
def factor(n):
 d={}
 i=2
 while i*i<=n:
  while n%i==0:
   n//=i
   d[i]=d.get(i,1)*i
  i+=1
 if n>1:d[n]=n
 return d
def info(q):
 r=next(iter(factor(q)))
 N=q*(q*q-1)//(1+q%2)
 D=factor(N)
 loss=Q(1,q+1)
 if r!=2:
  c=q*(q+(1 if q%4==1 else -1))//2
  loss+=Q((1+D[2]//2)**2,c)
 for p in D:
  if p!=r and p!=2:loss+=Q(2*(p-1),q*(q-1))
 return N,N*(1-loss),D
def req(D,y):
 tot=y
 for p,x in D.items():
  z=p*(x*x/y)**(p-1)
  if z>=1:return None
  tot+=y/p*(z+z**p/(1-z**p))
 return tot+2
if __name__=='__main__':
 for q in range(4,130):
  if len(factor(q))!=1:continue
  N,avail,D=info(q)
  candidates=(Q(i*q*q,50) for i in range(50,220))
  best,y=min((b,x) for x in candidates if (b:=req(D,x)) is not None)
  print(q,N,round(avail),round(best),round(y),list(D.values()),'***' if best>=avail else '')
