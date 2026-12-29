"""Check Section 17's polynomial support identities over exact finite fields.
Use a separate power-remainder recurrence and direct polynomial products.
The unit-circle root count is a characteristic-zero argument, not tested by
an inequality over a finite field. Test its monomial alternative by algebra.
"""
from itertools import combinations
from math import prod
from rank_bridge import field
from check_bridge import P,bridge,det
from random import Random

def poly(xs,p):
    a=[1]
    for x in xs:
        a.append(0)
        for i in range(len(a)-1,0,-1):
            a[i]=(a[i]-x*a[i-1])%p
    return a

def mul(A,B,p):
    v=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            v[i+j]=(v[i+j]+a*b)%p
    return v

def remainder(Q,p,hi):
    n=len(Q)-1
    a=[1]+[0]*(n-1)
    out=[a]
    for _ in range(hi):
        a=[(x-a[-1]*y)%p for x,y in zip([0]+a[:-1],Q[:0:-1])]
        out.append(a)
    return out

def support(top):
    count=checks=mono=0
    for N in range(4,top+1,2):
        p,g=field(N)
        G=[pow(g,i,p) for i in range(N)]
        for n in range(2,N):
            t=(n+1)//2
            for J in combinations(range(1,N),n-1):
                X=[G[0]]+[G[i] for i in J]
                Q=poly(X,p)
                if Q[t] or Q[n-t]:continue
                D=next(i for i in range(t+1,n+1) if Q[i])
                # Keep precisely the reflected gaps. Accidental modular zeroes
                # on just one side need not respect complex conjugation.
                if not Q[n-D] or any(Q[n-D+1:D]):continue
                Y=sorted(set(G)-set(X))
                H=poly(Y,p)
                A=mul(Q[:n-D+1],H,p)
                assert len(A)==N-D+1 and A[0]==1 and not any(A[1:D]) and A[D] and A[-1]
                assert all(sum(a*pow(y,-i,p) for i,a in enumerate(A))%p==0 for y in Y)
                R=remainder(Q,p,2*N)
                for s in range(n-D+1,D):
                    for k in range(N):
                        u=n-s
                        c=A[k] if k<len(A) else 0
                        assert R[u-1+k][u-1]==R[u+k][u]==c
                        checks+=1
                if 2*D==N:
                    assert len({pow(y,N//2,p) for y in Y})==1
                    mono+=1
                count+=1
    assert mono and count>mono
    print('PASS even orders through',top,'reflected gaps',count,'coefficient checks',checks,'centered',mono)

def arbitrary_cuts():
    from itertools import permutations
    rng=Random(30017)
    count=0
    for N in [8,10,12,14,16,18,20,24]:
        p,g=field(N)
        G=[pow(g,i,p) for i in range(N)]
        for n in range(3,8):
            for J in combinations(range(1,N),n-1):
                X=[1]+[G[i] for i in J]
                Q=poly(X,p)
                t=(n+1)//2
                if Q[t] or Q[n-t]:continue
                D=next(i for i in range(t+1,n+1) if Q[i])
                if not Q[n-D] or any(Q[n-D+1:D]):continue
                B=tuple(rng.sample(range(1,p),n))
                A=mul(Q[:n-D+1],poly(set(G)-set(X),p),p)
                for s in range(n-D+1,D):
                    u=n-s
                    U,V=B[:s],B[s:]
                    for k in range(D,len(A)):
                        if not A[k]:continue
                        E=list(range(n-1))+[u-1+k]
                        # Direct expansion (1), grouping permutations by mask.
                        masks={}
                        v=0
                        for w in permutations(B):
                            mask=tuple(int(x in U) for x in w)
                            if mask not in masks:
                                masks[mask]=det(X,[a+b for a,b in zip(mask,E)],p)
                            v+=masks[mask]*prod(pow(x,j,p) for x,j in zip(w,E))
                        f={x:pow(x,k,p) for x in B}
                        pred=(-1)**s*A[k]*det(X,range(n),p)*pow(prod(U),u-1,p)*bridge(U,V,f,p)
                        assert (v-pred)%p==0,(N,n,D,s,k)
                        count+=1
                break
    print('PASS direct expansions with variable cuts and frequencies',count)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    support(18)
    arbitrary_cuts()
