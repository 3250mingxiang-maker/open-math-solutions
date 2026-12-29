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
def vol(D=56):
    ep=(N+D-1)//D
    best=0
    count=0
    for l in range(0,160000,1000):
        h=l+1000
        f=N-l
        for b in range(L,f,1000):
            t=b+1000
            # A closed rectangle includes both endpoints. Round outwards.
            if la(t)<l:continue
            # (2b-ep-1/4)m+7/8 m^2 <= 1/8-2g + b(1+ep-b).
            A=2*b-ep-N//4
            B=N*N//8-2*G+t*(N+ep-b)
            m=(isqrt(4*A*A+14*B)+1-2*A)*2//7+1
            top=max(8*N,((f+R)*N+b-1)//b+8*min(N,t+m+h))-4*(N-h)
            assert A>0 and top*top>=256*G
            count+=1
            diff=f*(top*top-256*G)+32*N*(l*R-(N+l)*N)
            best=max(best,diff+3*N**3)
            assert diff<0,(l,b,m,top,diff)
    print('PASS volume',count,'rectangles; excess times 32 N^3 <=',best-3*N**3)
def verify(D=75):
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
        # A violation forces j > g/i - (i-epsilon)/2, decreasing in i.
        j=max(0,(2*G-I*I+e*I)//(2*I))
        if j+ p>2*X:continue
        mx=max(x,min(X,N//4))
        budget=mx*(N-2*mx)-2*G
        M=i*pos(w-X)
        A=p*max(0,i-ep,N-X-H-T)
        # If w is this small no endpoint belongs to S.
        E=0 if W<N-T+e else ep
        C=max(j*pos(r-E),pos(r-2*E)*pos(2*x-P-T))
        O=budget-M-A-C
        if O<r*max(0,N+e-T-W,i+j-X):continue
        l=la(W)
        if l<0:continue
        if r>0:
            # Some row misses at least m. If the quadratic at this
            # lower bound is positive it only increases thereafter.
            m=pos(N+e-l-W-(O+r-1)//r)
            if m>457000:continue
            if 8*O < 8*(r-ep)*m+7*m*m-2*N*m-N*N+16*G:continue
        lengths=[X-x,I-i,H-r,W-w,ep-e]
        k=lengths.index(max(lengths))
        if lengths[k]<=1:
            raise AssertionError((seen,(x,X,i,I,r,H,w,W,e,ep),j,p,O,l))
        box=[x,X,i,I,r,H,w,W,e,ep]
        a=2*k
        mid=(box[a]+box[a+1])//2
        for q in (a+1,a):
            nex=box.copy()
            nex[q]=mid
            todo.append(nex)
    print('PASS exterior d>=75',seen,'boxes including internal nodes')


def integer(d):
    g=d*d//50
    l=(445*d+999)//1000
    cap=T*d//N
    mcap=457*d//1000
    mc={a:min(16*d//100,max([m for m in range(d+1-a+1) if (a+m)**2>=8*(g+1)+4*(d+1)*m],default=-1)) for a in range(l,d+2)}
    count=0
    for x in range(1,mcap+1):
        B=x*(d-2*x)-2*(g+1)
        if B<0:continue
        for i in range(1,3*d//8+1):
            j=max(0,(g-i*(i-1)//2)//i+1)
            if j>2*x:continue
            for w in range(l,min(d+1,x+B//i)+1):
                lam=mc[w]
                if lam<0:continue
                e=int(w>=d+1-cap)
                for r in range(max(0,l-x,w-2*x+j),min(w,d+1-x-i)+1):
                    count+=1
                    p=w-r
                    A=p*max(0,i-1,d-x-r-cap)
                    C=max(j*max(0,r-e),max(0,r-2*e)*max(0,2*x-p-cap))
                    O=B-i*max(0,w-x)-A-C
                    if O<r*max(0,d+1-cap-w,i+j-x):continue
                    if r>0:
                        m=max(0,d+1-lam-w-O//r)
                        if m>mcap:continue
                        if 8*O<8*(r-1)*m+7*m*m-2*d*m-d*d+16*(g+1):continue
                    return False,(d,x,i,j,r,w,O,lam)
    return True,count

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions are required")
    vol()
    count=0
    for d in range(56,75):
        ok,n=integer(d)
        assert ok,n
        count+=n
    print("PASS exterior d=56..74",count,"integer tuples")
    verify()
