from pipeline_try import *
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
 for d,mu,T,L,L0,Z in tbl():
    if d<27 or mu>2:continue
    L=min(L0,L if mu else d+1)-mu
    init,prof=walk(d,mu,L,Z)
    eff=min((d*y/max(1,d-y-j) for y,j in prof))
    print(d,mu,L,Z,'init',init,'final',prof if prof!=init else '=', 'eff',round(eff,2))
