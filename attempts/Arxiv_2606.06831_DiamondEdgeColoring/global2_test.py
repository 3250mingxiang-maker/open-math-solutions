"""Integer interval bounds. Units 1/N throughout, squared quantities in 1/N^2."""
from math import isqrt
N=1000000
G=N*N//50
T=468000
L=445000
R=375000
def pos(x): return max(0,x)
def la(w):
    # Max lambda, assuming (w+lambda)^2 >= 8g+4lambda
    return min(160000,2*N-w-isqrt(max(0,4*N*N-4*N*w+8*G)))
def vol(D=46):
    ep=(N+D-1)//D
    best=0
    for l in range(0,160000,1000):
        h=l+1000
        f=N-l
        for b in range(L,f,1000):
            t=b+1000
            if la(t)<l:continue
            # (2b-ep-1/4)m+7/8 m^2 <= 1/8-2g + b(1+ep-b).
            A=2*b-ep-N//4
            B=N*N//8-2*G+t*(N+ep-b)
            m=(isqrt(4*A*A+14*B)+1-2*A)*2//7+1
            top=((f+R)*N+b-1)//b+8*min(N,t+m+h)-4*(N-h)
            assert top>0
            diff=f*(top*top-256*G)+32*N*(l*R-(N+l)*N)
            best=max(best,diff+3*N**3)
            if diff>=0:return (l,b,m,top,diff)
    print('volume OK; upper bound on excess x 32N^3 =',best-3*N**3)
def verify(D=46,limit=20000000):
    ep=(N+D-1)//D
    todo=[(0,457000, 0,R, 0,N+ep, L,N+ep,0,ep)]
    seen=0
    while todo:
        x,X,i,I,r,H,w,W,e,ep=todo.pop()
        seen+=1
        # Inclusive intervals. H upper bound on r.
        r=max(r,L-X,w-2*X)
        H=min(H,W,N+ep-x-i)
        p=max(0,w-H)
        P=min(2*X,W-r)
        if r>H or p>P or I==0:continue
        j=max(0,(2*G-I*I+e*I)//(2*I))
        if j+ p>2*X:continue
        mx=max(x,min(X,N//4))
        budget=mx*(N-2*mx)-2*G
        M=i*pos(w-X)
        A=p*max(0,i-ep,N-X-H-T)
        E=0 if W<N-T+e else ep
        C=max(j*pos(r-E),pos(r-2*E)*pos(2*x-P-T))
        O=budget-M-A-C
        if O<r*max(0,N+e-T-W,i+j-X):continue
        l=la(W)
        if l<0:continue
        if r>0:
            m=pos(N+e-l-W-(O+r-1)//r)
            if m>457000:continue
            if 8*O>=(8*(r-ep)*m+7*m*m-2*N*m-N*N+16*G):pass
            else:continue
        lengths=[X-x,I-i,H-r,W-w,ep-e]
        k=lengths.index(max(lengths))
        if lengths[k]<=1 or seen>limit:
            print("NOT EXCLUDED",seen,(x,X,i,I,r,H,w,W,e,ep),"j,p,O,l",j,p,O,l)
            return
        box=[x,X,i,I,r,H,w,W,e,ep]
        a=2*k
        mid=(box[a]+box[a+1])//2
        for q in (a+1,a):
            nex=box.copy()
            nex[q]=mid
            todo.append(nex)
    print('exterior OK',seen,'boxes')
if __name__=='__main__':
    vol()
    for D in [46,75,120,180]:
        print("d>=",D)
        verify(D)
