"""Separate exact checks on the algebra of Sections 13-15.
Use full signed expansions on small fields, not searches for matchings.
"""
from itertools import combinations,permutations
from math import prod,factorial
from random import Random
from collections import Counter
from rank_bridge import field

def parity(T):
    return (-1)**sum(x>y for i,x in enumerate(T) for y in T[i+1:])
def det(A,J,p):
    if len(set(J))<len(A):return 0
    M=[[pow(a,j,p) for j in J] for a in A];ans=1
    for i in range(len(A)):
        a=next((u for u in range(i,len(A)) if M[u][i]),None)
        if a is None:return 0
        if i!=a:
            M[i],M[a]=M[a],M[i];ans=-ans
        ans=ans*M[i][i]%p
        q=pow(M[i][i],-1,p)
        for k in range(i+1,len(A)):
            b=M[k][i]*q%p
            M[k]=[(y-b*x)%p for x,y in zip(M[i],M[k])]
    return ans
def P(B,p):
    return sum(prod(pow(b,j,p) for j,b in enumerate(w)) for w in permutations(B))%p

def tag(B,f,p,first):
    s=len(B)
    return sum(f[x]*P(B[:i]+B[i+1:],p)*
               (prod(B[:i]+B[i+1:]) if first else pow(x,s-1,p)) for i,x in enumerate(B))%p
def bridge(U,V,f,p):
    return (P(U,p)*tag(V,f,p,False)-tag(U,f,p,True)*P(V,p))%p

def verify_spur(top):
    rng=Random(201003)
    cases=0
    for n in range(2,top+1):
        m=n//2;t=n-m
        for D in range(t+1,n+1):
            p,g=field(D)
            G=[pow(g,i,p) for i in range(D)]
            X=G+rng.sample(sorted(set(range(1,p))-set(G)),n-D)
            B=tuple(rng.sample(range(1,p),n))
            f={b:pow(b,D,p) for b in B}
            ex=[1]
            for x in X:ex=[(a+x*b)%p for a,b in zip(ex+[0],[0]+ex)]
            assert not any(ex[m:D]) and ex[D]
            delta=det(X,range(n),p)
            h=D-m
            E=list(range(n-1))+[n-1+h]
            masks={}
            for F in combinations(range(n),m):
                mask=tuple(int(i in F) for i in range(n))
                masks[mask]=det(X,[a+b for a,b in zip(mask,E)],p)
            assert sum(bool(z) for z in masks.values())==2
            for U in combinations(B,m):
                V=tuple(x for x in B if x not in U)
                actual=0
                for w in permutations(B):
                    c=masks[tuple(int(x in U) for x in w)]
                    if c:actual+=c*prod(pow(x,j,p) for x,j in zip(w,E))
                pred=(-1)**(h-1)*ex[D]*delta*pow(prod(U),t-1,p)*bridge(U,V,f,p)
                assert (actual-pred)%p==0,(n,D,U)
                cases+=1
    print('PASS full exponent sums through',top,'cases',cases,flush=True)

def test_basis(n,raised=False):
    # Expand the two sides of the bridge into signed exponent lists
    # directly. The tag is moved to the front; powers in the other
    # entries are sorted. No determinant or field library is used.
    s=n//2;t=n-s
    d=Counter()
    for u in permutations(range(s)):
        for v in permutations(range(t)):
            powers=[a+b for a,b in enumerate(u)]+[a+b for a,b in enumerate(v)]
            powers[-1]+=int(raised)
            for i,eps in [(s+v.index(t-1),1),(u.index(0),-1)]:
                w=powers[:i]+powers[i+1:]
                if len(set(w))!=n-1:continue
                a=powers[i]
                d[a,tuple(sorted(w))]+=eps*(-1)**i*parity(w)
    d={k:v for k,v in d.items() if v}
    J=tuple(range(n-1))
    sig=(-1)**(s+s*(s-1)//2)
    if not raised:
        if n%2:
            assert d=={(s,J):sig,(s-1,J[:-1]+(n-1,)):sig},(n,d)
        else:assert d=={(s-1,J):2*sig},(n,d)
    else:
        assert n%2==0 and n>=4
        c=Counter()
        for (a,w),v in d.items():
            assert max(w)<n
            j,=set(range(n))-set(w)
            k=n-1-j
            assert a+k==s and k<=2
            for r in range(k+1):c[k-r]+=v*(-1)**r
        assert abs(c[2])==1
        return -c[0]*c[2]

def test_numeric():
    rng=Random(320100)
    count=0
    for n in range(2,11):
        m=n//2;t=n-m;p=211
        for _ in range(5):
            B=tuple(rng.sample(range(1,p),n))
            f={b:rng.randrange(p) for b in B}
            actual=0
            for U in combinations(B,m):
                V=tuple(x for x in B if x not in U)
                sgn=parity([B.index(x) for x in U+V])
                actual+=sgn*det(U,range(m),p)*det(V,range(t),p)*bridge(U,V,f,p)
            alt=det(B,range(n),p)*sum(f[x]*pow(x,m-1,p)*
                   pow(prod(y-x for y in B if x!=y),-1,p) for x in B)
            pred=alt*(-1)**(m+m*(m-1)//2)*(sum(B) if n%2 else 2)
            assert (actual-pred)%p==0,(n,actual%p,pred%p)
            count+=1
    print('PASS arbitrary tag vectors',count)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify_spur(7)
    test_numeric()
    for n in range(2,15):test_basis(n)
    print('PASS signed tag lists 2..14')
    print('PASS raised lists, integer constants',[(n,test_basis(n,True)) for n in range(4,15,2)])

