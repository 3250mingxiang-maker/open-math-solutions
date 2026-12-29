"""Full permutation audit independent of the permanent recursions in cut4.
The X determinant is computed in the ordinary power basis of the quotient
by a monic polynomial. This tests reflected gaps with generic coefficients.
"""
from itertools import permutations, combinations
from collections import Counter
from random import Random
from cut4 import COMBINATION, matrix
from check_support import remainder

def signature(L):
    return (-1)**sum(a>b for i,a in enumerate(L) for b in L[i+1:])

def direct(n,label):
    s,I,J,*special=label
    if special:
        ww=[1]*(s-1)+[0]*(n-s)+[2]
    else:ww=[1]*s+[0]*(n-s)
    extra=list(I)+list(J)+special
    A=n-1-sum(ww)
    P,Q=Counter(),Counter()
    for slots in permutations(range(n)):
        T=[i+ww[v] for i,v in enumerate(slots[:-1])]
        if len(set(T))<n-1:continue
        h=slots[-1]
        L=[None]*n
        for i,v in enumerate(slots[:-1]):L[v]=i+extra[v]-(A if ww[v] else 0)
        mark=extra[h]+(0 if ww[h] else A)
        del L[h]
        if len(set(L))<len(L):continue
        assert min(L)>=0
        # Last determinant column moves into the one remaining hole.
        # In the correction column X^n contributes via degree n-1.
        minus=signature(T+[next(x for x in range(n) if x not in T)])
        dest=Q if n in T else P
        dest[mark,tuple(sorted(L))]+=minus*(-1)**(h+s)*signature(L)
    return tuple({key:w for key,w in a.items() if w} for a in (P,Q))

def certificate():
    goal=(5,tuple(range(6)))
    target=Counter();error=Counter()
    rows,K,M,g=matrix(7,6)
    for name,p,q in rows:
        a,b=direct(7,name)
        assert a==p and b==q,(name,a,p,b,q)
        if name in COMBINATION:
            c=COMBINATION[name]
            target.update({k:w*c for k,w in a.items()})
            error.update({k:w*c for k,w in b.items()})
    assert {k:w for k,w in target.items() if w}=={goal:4}
    assert not any(error.values())
    print('PASS independent 7! expansions for all',len(rows),'rows and exact two-block certificate')

def determinant(M,p):
    M=[list(r) for r in M]
    d=1
    for j in range(len(M)):
        k=next((i for i in range(j,len(M)) if M[i][j]),None)
        if k is None:return 0
        if k!=j:M[k],M[j]=M[j],M[k];d=-d
        d=d*M[j][j]%p
        inv=pow(M[j][j],-1,p)
        for i in range(j+1,len(M)):
            t=M[i][j]*inv%p
            if t:M[i]=[(a-b*t)%p for a,b in zip(M[i],M[j])]
    return d

def coefficient_test():
    rng=Random(20261229)
    count=main=err=0
    for n in range(6,14):
        p=1000003
        for D in range((n+1)//2+2,n):
            q=n-D
            Q=[1]+[rng.randrange(1,p) if i<=q or i>=D else 0 for i in range(1,n+1)]
            # a_k in the paper, here without assuming the base polynomial divides 1-Z^N.
            R=remainder(Q,p,4*n)
            A=[1]
            for j in range(1,3*n+1):
                A.append(((Q[j] if j<=q else 0)-sum(Q[i]*A[j-i] for i in range(1,min(n,j)+1)))%p)
            for s in range(q+1,D-1):
                v=n-s
                for u in range(3):
                    # Enumerate all prefixes including potentially colliding ones.
                    nz=s-1-int(u==1)
                    for ones in combinations(range(n-1),nz):
                        for z in ([None] if u==2 else [j for j in range(n-1) if j not in ones]):
                            W=[2 if j==z else int(j in ones) for j in range(n-1)]
                            T=[j+w for j,w in enumerate(W)]
                            if u==2:
                                ordinary=W==[0]*v+[1]*(s-1)
                                correction=False
                            else:
                                ordinary=any(W==[0]*(v-2+u)+[1]*l+[2,0]+[1]*(nz-l) for l in range(nz+1))
                                correction=W==[0]*(v-1+u)+[1]*nz+[2]
                            assert (len(set(T))==n-1)==(ordinary or correction)
                            if not ordinary and not correction:continue
                            for K in (D,D+1,D+2,2*D+1):
                                L=n-1+K-s-1+u
                                det=determinant([R[j] for j in T+[L]],p)
                                predicted=(-1)**(s+int(u>0))*(A[K] if ordinary else -Q[1]*A[K-1])
                                assert det==predicted%p,(n,D,s,u,K,W)
                                count+=1;main+=int(ordinary and det!=0);err+=int(correction and det!=0)
    print('PASS quotient determinants 6..13',count,'nonzero main',main,'nonzero correction',err)
    assert main and err

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    certificate();coefficient_test()
