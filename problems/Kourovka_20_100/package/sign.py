from explore import *
def sig(A,B,p):
    D=Counter()
    for t in permutations(A):
        Y=[a*b%p for a,b in zip(t,B)]
        if len(set(Y))==len(A):
            sgn=(-1)**sum(x>y for i,x in enumerate(Y) for y in Y[:i])
            D[tuple(sorted(Y))]+=sgn
    return sum(abs(v) for v in D.values()),len(D)
for p in (5,7,11,13):
    for k in range(2,min(p-1,9)):
        B=range(1,k+1)
        x=[]
        for u in combinations(range(2,p),k-1):
            A=(1,)+u
            if min(tuple(sorted((x*pow(y,-1,p))%p for x in A)) for y in A)!=A:continue
            if sig(A,B,p)[0]==0:x.append((A,sig(B,A,p)[0]))
        print(p,k,len(x),x[:4],flush=True)
