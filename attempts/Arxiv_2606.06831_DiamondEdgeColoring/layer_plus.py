from verify_bounds import *
from pipeline_try import tbl
def layer(d,mu,ts,L,Z,lim,deep=False):
 M,T=d+1,max(ts)
 cap=[]
 for k in range(3):
    cap.append(max([0]+[a for a in ts if budget(d,a)>=(M-a-1)*mu+max(mu,k)+k*max(0,M-a-mu-1)])+mu)
 for t in ts:
    s=M-t
    for X,Y in product(range(Z,d+1),range(lim)):
     for c in range(max(0,X-t,Y-t,X+Y-M+mu),min(X,Y,s-2)+1):
        p,r=X+Y-2*c,s-c-2
        TC=max([mu]+[a+mu for a in ts if budget(d,a)>=2*(M-a-mu)])
        TP=max([mu]+[a+mu for a in ts if budget(d,a)>=(M-a-mu)])
        o=max(0,M-TC-c-p)
        for j in range(r+1):
            k=r-j
            # h remote W vertices not in previous layer bound,
            # they miss z if previous counted all layers through dist(z)+1.
            loss=(max(mu,X+j*deep)+max(mu,Y+j)+c*max(mu,2+o)
                +j*max(mu,1+int(deep)+max(0,L-c-p))+k*mu
                +p*(k+1)+p*max(0,j+1-TP)
                +max(0,c*(2*t-p-TC+2)+j*max(0,L-p-max(mu-1-int(deep),L-c-p,0))))
            if loss>budget(d,t):continue
            # Total G neighbors from j to S outside U. Bound above by budget after other charges.
            slack=budget(d,t)-loss
            C_extra=max(0,c*(2*t-p-TC+2)+j*max(0,L-p-max(mu-1-int(deep),L-c-p,0)))
            Qmax=slack+C_extra+j*max(mu-1-int(deep),0,L-c-p)
            rmax=0
            for a in ts:
                if budget(d,a)<M-a-mu:continue
                gap=d-a-mu-c-p
                cap=a+mu-1
                if gap>0: cap=min(cap,mu+(budget(d,a)-(M-a-mu)+Qmax)//gap)
                rmax=max(rmax,cap)
            loss+=p*(max(0,j-rmax)-max(0,j+1-TP))
            if loss<=budget(d,t):
                yield (t,X,Y,c,j,k,loss,budget(d,t),TC,TP)
def walk(d,mu,L,Z):
 ts=edge_types(d,mu)
 def reduce(rows):
    return sorted((y,j) for y,j in set(rows) if not any(x<=y and k<=j and (x,k)!=(y,j) for x,k in rows))
 init=reduce([(Z,0)]+[(Y,j) for t,X,Y,c,j,k,loss,bgt,tc,tp in layer(d,mu,ts,L,Z,Z)])
 prof=init
 while min(prof)[0]>0:
    rows=prof.copy()
    for t,X,Y,c,j,k,loss,bgt,tc,tp in layer(d,mu,ts,L,min(prof)[0],Z,True):
        if any(y<=Y and h<=j for y,h in prof):continue
        v=min(x2 for x,x2 in prof if x<=X)
        if v-j>t-X+c:continue
        p2=max(0,v-j)
        if loss+p2+k*min(p2,max(0,Z-mu))<=bgt:rows.append((Y,j))
    nxt=reduce(rows)
    if nxt==prof:break
    prof=nxt
 return init,prof
if __name__=='__main__':
 for d,mu,T,L,L0,Z in tbl('path_improved.log'):
    if d<34 or mu>2:continue
    Z=min(Z,d*33//100)
    L=min(L0,L if mu else d+1)-mu
    init,prof=walk(d,mu,L,Z)
    eff=min((d*y/max(1,d-y-j) for y,j in prof))
    print(d,mu,L,Z,'init',init,'final',prof if prof!=init else '=', 'eff',round(eff,2))
