from short_complement import prime,coefficients
from time import perf_counter
import sys
import gmpy2 as g
def extra(E,j):
    # Complement H, h_j(B)=(-1)^j e_j(H); e2(B)=h2(H).
    # Apply inversion, clear two factors of e_d(H).
    a=(E[1]**2-E[2])*E[-1]**2*E[j-1]**2
    b=(E[-2]**2-E[-3]*E[-1])*E[j+1]**2
    return a-b
def run(bound,cutoff=16384):
    assert 2<=bound<=cutoff
    qs=[i for i in range(3,cutoff+1,2) if prime(i)]
    small=g.primorial(cutoff)
    start=perf_counter()
    E=[g.mpz(1)]
    tests=exceptions=0
    for d in range(1,bound+1):
        E.append(g.mpz(0))
        for j in range(d,0,-1):E[j]=g.add(E[j],g.mul(E[j-1],d))
        if d%2:continue
        j=d//2
        tests+=1
        N=g.gcd(E[j],extra(E,j))
        while N>1:
            a=g.gcd(N,small)
            if a==1:break
            N//=a
        if N>1:
            exceptions+=1
            Q=2
            for q in qs:
                F=coefficients(d,q,int(N))
                if g.gcd(N,int(F[j]))==1:Q*=q
                if Q>=N:break
            assert Q>=N,(d,j,N,Q)
            print('extra',d,j,N,q,flush=True)
        if d%256==0 or d==bound:print('through',d,'pairs',tests,'extra',exceptions,'seconds',round(perf_counter()-start,2),flush=True)
    assert tests==bound//2
    print('PASS centered d <=',bound,'p >',cutoff)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(int(sys.argv[1]))
