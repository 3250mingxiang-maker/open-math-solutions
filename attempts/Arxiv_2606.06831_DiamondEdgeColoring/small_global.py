from global_test import *
def integer(d):
    g=d*d//50
    l=(445*d+999)//1000
    ep=1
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
                    A=p*max(0,i-1+e,d-x-r-cap)
                    C=max(j*max(0,r-e),max(0,r-2*e)*max(0,2*x-p-cap))
                    O=B-i*max(0,w-x)-A-C
                    if O<r*max(0,d+1-cap-w,i+j-x):continue
                    if r>0:
                        m=max(0,d+1-lam-w-O//r)
                        if m>mcap:continue
                        if 8*O<8*(r-1)*m+7*m*m-2*d*m-d*d+16*(g+1):continue
                    return False,(d,x,i,j,r,w,O,lam)
    return True,count
if __name__=='__main__':
 for d in range(45,201):
    a,n=integer(d)
    if not a or d%10==0:print(a,d,n)
