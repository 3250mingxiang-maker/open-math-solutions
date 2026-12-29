import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:os.environ[v]='1'
from math import sqrt
import numpy as np
def roots(g):
 T=(1+sqrt(1-16*g))/4
 A=1-T
 def good(c):
    H=max(A-c,0)
    return (2*c-H)**2 >= 32*g+7*H*H
 r=next(i/10000 for i in range(0,10001) if good(i/10000))
 return T,r,max((x-2*x*x-2*g)/(A-x) for x in (i/10000 for i in range(0,int(T*10000))))
def ext(g,L,step=.002):
 T,_,icap=roots(g)
 best=(0,)
 for t in np.arange(.01,T,step):
    beta=t-2*t*t-2*g
    if beta<0:continue
    p,i=np.ogrid[0:min(t,L)+step:step,step:min(1-t,icap)+step:step]
    r=L-p
    # end cost of S deficit+out, r has at least 1-T neighbors inside S. 
    R=1-T
    cost=i*(L-t+p)+r*max(0,R-L)
    j=np.minimum(2*t-p,(beta-cost)/r)
    j=np.minimum(j,(beta-i*(L-t+p)+r*(t-i))/(2*r))
    ok=(i+r<=1-t)&(j>=0)
    val=np.where(ok,i*(i/2+j),-1)
    if np.max(val)>best[0]:
        x,y=np.unravel_index(np.argmax(val),val.shape)
        best=(float(val[x,y]),float(t),float(p[x,0]),float(i[0,y]),float(j[x,y]))
 return best
if __name__=='__main__':
 for g in [.017,.018,.019,.02,.021,.022,.023,.024,.025,.026,.027,.028,.029,.03,.03125]:
    T,L,cap=roots(g)
    print(g,round(T,4),L,round(cap,4),*(round(k,5) for k in ext(g,max(T+.001,L),.004)))
