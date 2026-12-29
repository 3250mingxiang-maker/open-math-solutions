from verify_bounds import *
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
        TC=cap[max(0,2-mu)]
        TP=cap[max(0,1-mu)]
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
            yield (t,X,Y,c,j,k,loss,budget(d,t),TC,TP)
if __name__=='__main__':
 for d in range(19,29):
    for mu in range(4):
        ts=edge_types(d,mu)
        if not ts:continue
        L=(d*2//5)+1+mu
        Z=L
        rows=list(layer(d,mu,ts,L,Z,Z))
        lo=min([Z]+[w[2] for w in rows])
        deep=list(layer(d,mu,ts,L,lo,lo,True))
        print(d,mu,L,'layer4',lo,len(rows),'deep',len(deep),min(rows,key=lambda w:w[2],default='-'),min(deep,key=lambda w:w[2],default='-'))
