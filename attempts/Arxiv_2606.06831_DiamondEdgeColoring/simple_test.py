from path_test import *
def simple(d,mu,g=0):
 M=d+1
 ts=[a for a in edge_types(d,mu) if budget(d,a)>=mu*(M-a)+2*g]
 if not ts:return
 T=max(ts)
 rows=table(d,mu,ts,g)
 if not rows:return
 L=min(rows)
 R1=max((budget(d,a)-2*g)//(M-a-mu) for a in ts)
 R2=R1
 for X in rows:
    for a,b,l,q,j in rows[X]:
        # y outside A as common W vb edge, y costs >=M-a-mu-b OR q-1 private
        rem=budget(d,b)-2*g
        if q<=mu+1: R2=max(R2,b+R1); continue
        for k in range(0,min(R1,M-b-2)+1):
            if k*(M-a-mu-b)>rem: continue
            R2=max(R2,k+min(b,(rem-k*(M-a-mu-b))//(q-mu-1)))
 R2=min(d-L+1,R2)
 res=(0,None)
 for t in ts:
    s=M-t
    for i in range(1,min(s-1,R2)+1):
      for j in range(2*t+1):
        ext=i*(i-1)//2+i*j
        if ext<=res[0]:continue
        for p in range(2*t-j+1):
            r=max(0,L-p)
            if i+r>s: continue
            cost=i*(r+p-t)+(i-1)*p+j*max(0,r-1)
            if cost<=budget(d,t)-2*g:res=(ext,(t,i,j,p,r,cost))
 print(d,mu,T,L,R1,R2,res)
if __name__=='__main__':
 for d in [18,19,20,21,22,23,24,25,26,30]:
    for mu in range(3):simple(d,mu)
