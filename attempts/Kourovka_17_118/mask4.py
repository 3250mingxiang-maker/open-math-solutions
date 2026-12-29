from block4 import *

def maskA(m,ds):
    A={}
    for col,d in enumerate(ds):
        for w,s in support(d):
            b=len(w)-len(w.rstrip('y'))
            for j in range(0,b+1):
                for mon,c in Mentry(w,0,-j).items():
                    k=(j,mon)
                    if k not in A:A[k]=np.zeros(len(ds),dtype=np.int64)
                    A[k][col]+=s*c
    return sorted(A),np.stack([A[k] for k in sorted(A)])
def find(m,p=1009):
    t=perf_counter()
    ds=diagrams(m)
    K,A=maskA(m,ds)
    J,R=red(A[:-1],p)
    U=(A[-1]-A[-1,J]@R)%p
    print('mask',m,p,A.shape,len(J),np.count_nonzero(U),round(perf_counter()-t,2),flush=True)
    if U.any():
        col=int(np.flatnonzero(U)[0])
        print('sol',[(ds[j],int(-c%p)) for j,c in zip(J,R[:,col]) if c]+[(ds[col],1)],U[col],flush=True)
        return True
if __name__=='__main__':
    for m in range(2,9):find(m)
