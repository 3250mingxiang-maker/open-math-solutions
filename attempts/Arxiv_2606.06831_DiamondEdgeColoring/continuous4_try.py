import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:os.environ[v]='1'
from continuous_try import roots
import numpy as np
def ext(g,L,T,step=.01,eps=0,extra=True,lam=0):
 best=(0,)
 for t in np.arange(.02,T,step):
    beta=t-2*t*t-2*g
    if beta<0:continue
    p,r,i=np.ogrid[0:2*t:step,max(.0001,L-t):1-t+eps:step,step:.5:step]
    R=1-T
    bare=i*np.maximum(0,r+p-t)+np.maximum(np.maximum(0,i-eps)*p,p*np.maximum(0,1-t-r-T))
    base=np.maximum(0,1-lam-r-p)
    # O >= r(base-m), O >= (r-e)m + m^2 - (1+m)^2/8+2g
    B=2*r-eps-.25
    m=(-B+np.sqrt(np.maximum(0,B*B+3.5*(.125-2*g+r*base))))/1.75
    cost=bare+r*np.maximum.reduce(np.broadcast_arrays(0,R-r-p,base-m))
    j=np.minimum(2*t-p,(beta-cost)/np.maximum(1e-12,r-eps))
    j=np.minimum(j,(beta-bare+r*(t-i))/(r+np.maximum(0,r-eps)))
    ok=(i+r<=1-t+eps)&(j>=0)&(r+p>=L)
    if extra:
        ok&=(cost+np.maximum(0,r-2*eps)*np.maximum(0,2*t-p-T)<=beta)
    val=np.where(ok,i*((i-eps)/2+j),-1)
    if np.max(val)>best[0]:
        x,y,z=np.unravel_index(np.argmax(val),val.shape)
        best=(float(val[x,y,z]),float(t),float(p[x,0,0]),float(r[0,y,0]),float(i[0,0,z]),float(j[x,y,z]))
 return best

if __name__=='__main__':
 for g,L,T in [(.022,.447,.46),(.021,.455,.46),(.021,.45,.46),(.020834,.45,.46),(.02,.45,.46),(.019,.44,.465),(.018,.43,.47),(.016,.42,.47)]:
    print(g,L,T,*(tuple(round(k,4) for k in ext(g, max(L,2*(2*g+lam)**.5-lam),T,.009,ep,True,lam)) for ep,lam in [(0,0),(.008,0),(.02,0),(.01,.02),(.01,.08)]))
