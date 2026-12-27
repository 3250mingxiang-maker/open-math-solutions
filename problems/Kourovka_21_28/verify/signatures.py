if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from signed import *
from alternating import partitions
def signature(t,n,q):
    def perm(p):
        a=[]
        for k in p:
            d=k
            while d%q==0:d//=q
            for x in divisors(d):a+=[x]*(phi(x)*k//d)
        for i in range(sum(p)-dim(t,n)): a.remove(1)
        return tuple(sorted(a))
    P={perm(p) for m in [dim(t,n)+1,dim(t,n)+2] for p in partitions(m)}
    law=[Counter({((),0):F(1)})]
    for h in range(1,n+1):
        L=Counter()
        for j in range(1,h+1):
            for b in [0,1]:
                v=q**j-(-1)**b
                for k in divisors(v):
                    for (s,sign),p in law[h-j].items():
                        L[tuple(sorted(s+(k,)*(2*j))),sign^b]+=p*F(phi(k),2*h*v)
        assert sum(L.values())==1
        law.append(L)
    return 2*sum(v for (s,sign),v in L.items() if (t=='-')==sign and s not in P)
