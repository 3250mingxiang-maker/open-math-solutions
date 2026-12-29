from verify_bounds import *
def fourth(d,mu,ts,L,Z,stop=None):
 M,T=d+1,max(ts)
 # a root neighbor with 1 or 2 ordinary neighbors outside A must pay for those misses
 cap=[]
 for k in range(3):
    cap.append(max([0]+[a for a in ts if budget(d,a)>=(M-a-1)*mu+max(mu,k)+k*max(0,M-a-mu-1)])+mu)
 for t in ts:
    s=M-t
    for X,Y in product(range(Z,d+1),range(Z if stop is None else stop)):
     for c in range(max(0,X-t,Y-t,X+Y-M+mu),min(X,Y,s-2)+1):
        p,r=X+Y-2*c,s-c-2
        TC=cap[max(0,2-mu)]
        TP=cap[max(0,1-mu)]
        o=max(0,M+1-TC-c-p-1)
        for j in range(r+1):
            k=r-j
            # remote w in W costs >=Z if adjacent in F to z or y. If neither,
            # both z,y miss links, and w itself pays two units.
            for h in range(k+1):
                # h remote vertices missing both endpoint links. To use Z we 
                # require a global lower on earlier layers, see note.
                loss=(max(mu,X+h)+max(mu,Y+j+h)+c*max(mu,2+o)
                      +j*max(mu,1+max(0,L-c-p))+h*max(mu,2)+(k-h)*max(mu,Z)
                      +p*(k+1)+p*max(0,j+1-TP)
                      +max(0,c*(2*t-p-TC+2)+j*max(0,L-p)))
                if loss<=budget(d,t): yield (t,X,Y,c,j,k,h,loss,budget(d,t),TC,TP)
if __name__=='__main__':
 for d in range(19,28):
    for mu in range(4):
        ts=edge_types(d,mu)
        if not ts:continue
        L=(d*2//5)+1+mu
        Z=L
        rows=list(fourth(d,mu,ts,L,Z))
        print(d,mu,L,len(rows),rows[:1])
