"""Exceptional simple groups. Prime-power parameters, regular cells and
root-space centralizers in small characteristic. No randomized certificates.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import json
import numpy as np

from type_a import cycles, fields, pt, factors

# N, s, exponent of q+1, d bound, Sylow constant, class exponent,
# field/graph loss exponent and field cutoff.
types = {
    "E8": (120,8,8,1,16384,112,124,4),
    "E7": (63,7,7,2,1024,54,66,5),
    "E6": (36,6,6,3,128,32,26,5),
    "2E6": (36,6,6,3,128,32,26,5), # twisted exceptional E6
    "F4": (24,4,4,1,128,16,26,4),
    "G2": (6,2,2,1,4,6,7,8),
    "3D4": (12,4,4,1,16,16,14,5),  # triality, twisted D4
    "2F4": (12,2,4,1,32,18,13,5),
    "2G2": (3,1,1,1,2,4,4,11),
    "2B2": (2,1,1,1,2,4,3,12),
}
degrees = {"E8":[2,8,12,14,18,20,24,30],
           "E7":[2,6,8,10,12,14,18],
           "E6":[2,5,6,8,9,12], "2E6":[2,5,6,8,9,12],
           "F4":[2,6,8,12],"G2":[2,6],
           "3D4":[2,6,12,-4], "2F4":[1,4,12,-3],
           "2G2":[1,6,-3],"2B2":[1,4,-2]}


def fieldtest(a):
    N,s,l,d,c,y,b,k = types[a]
    q=2**k
    dim=2*N+s
    M=c*(q+1)**l
    if s>1:
        assert 6*d*(q+1)**(s-1)<=(q-1)**s
    rho=F(q-1,q)**s/4
    L=F(1,q**y)
    if a in ("E6","2E6","E7"):
        L *= 2*d*d*F(q+1,q)**l
    elif a in ("G2","2F4","2G2","2B2"):
        L *= 2
    m=rho-M*M*L*(dim+1)*(k+1)-12*d*k*F(M*M,q**b)
    m-=36*k*d*(F(M*M,q**dim)+F(1,q**s))
    assert m>0
    if a not in ("2G2","2B2"):
        # Degree multiplicities for primitive divisors.
        seq=degrees[a]
        for e in range(1,max(seq)+1):
            phi=sum(gcd(i,e)==1 for i in range(e))
            mult=sum(1 if t>0 else -1 for t in seq if t%e==0)
            assert mult>=0 and phi*mult<=l
        w=prod(t for t in seq if t>0)
        assert all(pt(w,p)<=c for p in factors(w))
    return [a,k,str(m)]


def ordadj(a,q):
    m=prod((q**t-(-1 if a=="2E6" and t%2 else 1)) for t in degrees[a] if t>0)
    den=prod(q**(-t)-1 for t in degrees[a] if t<0)
    assert m%den==0
    return q**types[a][0]*(m//den)


def parameters(a,q,r,f):
    N,s=types[a][:2]
    d = {"E7":gcd(2,q-1),"E6":gcd(3,q-1),"2E6":gcd(3,q+1)}.get(a,1)
    outer = 3 if a=="3D4" else 2 if (a in ("E6","2E6") or (a,r) in (("F4",2),("G2",3))) else 1
    D=ordadj(a,q)
    S=D//d
    A=D*f*outer
    primes=set(factors(f*outer))
    for t in degrees[a]:
        if t>0:
            primes.update(factors(q**t-(-1 if a=="2E6" and t%2 else 1)))
    primes=sorted(p for p in primes if A%p==0 and p!=r)
    assert D%d==0 and pt(S,r)==q**N and prod(pt(A,p) for p in primes)*pt(A,r)==A
    return S,D,A,primes


def labels(a,q,r,f,b):
    N,s = types[a][:2]
    T=(q-1)**s
    if a=="E7":
        T//=gcd(q-1,2)
    if a=="E6":
        T//=gcd(q-1,3)
    if a=="2E6":
        T=(q*q-1)**2*(q-1)**2//gcd(q+1,3)
    if a=="3D4":
        T=(q**3-1)*(q-1)
    loss=0
    if (a,r)==("3D4",3):
        loss=(q-1)**2
    elif a in ("E6","2E6") and r==2:
        loss=(q-1)**4
        if a=="E6" and f%2==0:
            loss+=(isqrt(q)-1)**6+(q-1)**2*(isqrt(q)-1)**2
    elif a=="F4" and r==2 and f%2:
        loss=(q-1)**2
    elif f%r==0:
        v=r**(f//r)
        if a=="2E6":
            loss=(v*v-1)**2*(v-1)**2
        elif a=="3D4":
            loss=(v**3-1)*(v-1)
        else:
            loss=(v-1)**s
    return T,loss,(max(T-loss,0)+b-1)//b


def classbound(a,p,q,S,D):
    d=D//S
    if d%p==0:
        j=7 if a=="E7" else 6
        exponent=72 if j==7 else 40
        return F(d*(q+1)**j*q**exponent,S)
    lower={
        "E8": q**112 if p==2 else (q-1)*q**113,
        "E7": F((q-1)*q**53,2 if p==2 else 1),
        "E6": q**32,
        "2E6": (q-1)*q**31,
        "F4": q**16 if p==2 else (q-1)*q**29,
        "G2": q**8 if p==2 else (q-1)*q**5,
        "3D4": q**16 if p==2 else (q-1)*q**17,
        "2F4": (q-1)*q**17,
        "2G2": (q-1)*q**3 if p==2 else F(q**6,2),
        "2B2": F(q**4,2),
    }
    return F(1,lower[a])


def outercost(a,q,r,f,p,S,D):
    d = D//S
    W = pt(D,p)**2
    value = 0
    # In each order-p subgroup of the outer quotient the p-1 generators
    # cancel the divisor in the ordered-pair test.
    if p==2 and a in ("E6","2E6"):
        value += d*q**52
    if p==2 and a=="G2" and r==3 and f%2:
        value += ordadj("2G2",q)
    if p==3 and a=="3D4":
        value += 2*q**14
    if f%p==0 and not ((a,p) in (("2E6",2),("3D4",3))):
        v=r**(f//p)
        value += ordadj(a,v)
        if a=="E6" and p==2:
            value += ordadj("2E6",v)
    return F(W*value,S)


def f4spin():
    W=cycles(9,2)
    cnt=[]
    for j in range(0,5,2):
        cnt.append(W[j]*2**j*sum(comb(9-2*j,a) for a in range(10-2*j) if (j+a)%4==0))
    assert cnt==[136,400,272]
    return 2*sum(cnt)-1


def low(a,q,r,f,trace=False):
    S,D,A,primes=parameters(a,q,r,f)
    Dr=pt(S,r)*pt(A,r)
    W=max(pt(S,p)*pt(A,p) for p in primes)
    T,E,j=labels(a,q,r,f,pt(A//S,r))
    assert j*Dr<=S
    inside=outside=F(0)
    for p in primes:
        m=pt(D,p)-1
        if (a,q,p)==("F4",3,2):
            m=f4spin()
        inside += F(m*m,p-1)*classbound(a,p,q,S,D)
        outside += outercost(a,q,r,f,p,S,D)
        if trace:
            print(p,m,int(inside*1000),int(outside*1000))
    tests={"all":F(j*Dr-6*max(Dr,W),S)-inside-outside}
    if j>=(3 if r==2 else 2):
        k=j-(2 if r==2 else 1)
        tests["first"]=F(k*(Dr-6*W),S)-inside-outside
    name=max(tests,key=tests.get)
    return [a,q,T,E,j,Dr,W,str(inside),str(outside),name,str(tests[name])]


def enumerate_low():
    for a in types:
        for q,r,f in sorted(fields(1<<types[a][-1])):
            if q==2:
                continue
            if a in ("2G2","2F4","2B2") and (r!=(3 if a=="2G2" else 2) or f<3 or not f%2):
                continue
            yield low(a,q,r,f)



def root_rows(n):
    """Rows of the Weyl action on simple roots in a signed Cartan basis.
    Work with Python integers even inside the small NumPy matrices.
    """
    assert n in (4,6,7)
    I=np.eye(n,dtype=object)
    C=2*I
    edges=[(i,i+1) for i in range(3 if n==4 else 4)]
    if n>=6:
        edges.append((2,5))
    if n==7:
        edges.append((4,6))
    for i,j in edges:
        C[i,j]=C[j,i]=-1
    if n==4:
        C[1,2]=-2
    refs=[I-C[:,i,None]*I[i] for i in range(n)]
    roots=list(I.copy())
    refl={tuple(e):g for e,g in zip(roots,refs)}
    for a in roots:
        for g in refs:
            b=a@g
            if tuple(b) in refl:
                continue
            roots.append(b)
            refl[tuple(b)]=g@refl[tuple(a)]@g
    roots=np.array(roots,dtype=object)
    assert len(roots)=={4:48,6:72,7:126}[n]
    if n==6:
        flip=roots[:,[4,3,2,1,0,5]]
        assert set(map(tuple,flip))==set(map(tuple,roots))
        assert sum(all(x==y) for x,y in zip(roots,flip))==24
    if n==4:
        top=refl[(2,3,4,2)]
        gens=[top@refs[0],refs[2]@refs[3]]
    else:
        top=refl[(1,2,3,2,1,2)+(0,)*(n-6)]
        w=I.copy()
        for i in (4,3,2,1,0,5,2,1,3,2,4,3,5,2,1,0):
            w=w@refs[i]
        gens=[refs[0]@refs[1],refs[4]@refs[3],top@refs[5],w]
    W=[I]
    seen={tuple(I.flat)}
    for a in W:
        for g in gens:
            x=a@g
            if tuple(x.flat) not in seen:
                W.append(x)
                seen.add(tuple(x.flat))
    assert len(W)==(9 if n==4 else 81)
    T=np.array(list(product(range(3),repeat=n)),dtype=object)
    v=next((t for t in T[1:] if not np.any(t@C%3)),None)
    assert (v is not None)==(n==6)
    if v is not None:
        assert len({tuple(x) for x in (T@C.T)%3})==3**5
    scores=Counter()
    for w in W:
        if not np.all(w@w@w==I):
            continue
        fixed=roots[np.all(roots@w==roots,axis=1)]
        assert (n+2*sum(w.diagonal()))%3==0 and (len(roots)-len(fixed))%3==0
        rank=(n+2*sum(w.diagonal()))//3
        good=T[np.all(T@(I+w+w@w).T%3==0,axis=1)]
        count=rank+(len(roots)-len(fixed))//3+np.sum(good@fixed.T%3==0,axis=1)
        assert np.all((count-n)%2==0)
        if v is not None:
            tags=good@v%3
        else:
            tags=[0]*len(good)
        scores.update((int(a),int(b)) for a,b in zip((count-n)//2,tags))
    assert scores.pop((len(roots)//2,0))==1
    return [[i,j,c] for (i,j),c in sorted(scores.items())]


def binary(a,roots):
    # The centralizer exponents at small primes in F4 and E6 are
    # independently extracted from character tables, also for the Tits group.
    if a=="Tits":
        S=17971200
        A=2*S
        primes=[3,5,13]
        powers={3:2,5:1,13:0}
    else:
        S,D,A,primes=parameters(a,2,2,1)
        powers={"F4":{5:4,7:3,13:0,17:0},
                "E6":{3:15,5:6,7:12,13:0,17:0,31:1,73:0}}.get(a,{})
    u=pt(S,2)
    limit=max(pt(A,p) for p in primes)
    total=F(0)
    for p in primes:
        if p==3 and a in ("F4","2E6","E7"):
            n={"F4":4,"2E6":6,"E7":7}[a]
            assert pt(A,3)==3**n*(9 if n==4 else 81)
            term=sum(z*z*2**h for h,t,z in roots[n])
        else:
            m=powers[p] if powers else {"2E6":20,"E7":36,"E8":64}[a]
            term=(pt(A,p)-1)**2*2**m
        total+=F(term,p-1)
    left=u-total-6*limit
    assert left>0
    return [a,u,limit,str(total),str(left)]


def special(a,q):
    # Full outer Sylow losses, checked against fresh simple_cases.tsv
    # later in the audit stage. No dependency on an earlier replay.
    cost={("3D4",2):{3:2676240,7:117600,13:52},
          ("G2",3):{2:516672,7:42,13:78}}[a,q]
    S,D,A,primes=parameters(a,q,q,1)
    assert sorted(cost)==primes
    loss=sum(cost.values())
    Dr=pt(S,q)*pt(A,q)
    W=max(pt(S,p)*pt(A,p) for p in primes)
    T=labels(a,q,q,1,1)[2]
    net=T*Dr-6*max(Dr,W)-loss if q==2 else (T-1)*(Dr-6*W)-loss
    assert net>0
    return [a,q,T,Dr,W,loss,net]


def main():
    t=[fieldtest(a) for a in types]
    l=list(enumerate_low())
    assert [(x[0],x[1]) for x in l if F(x[-1])<=0]==[("G2",3)]
    for name,seq in (("tails",t),("small fields",l)):
        row=min((x for x in seq if F(x[-1])>0),key=lambda x:F(x[-1]))
        print(name,len(seq),"least positive",row[:2],"floor in millionths",int(10**6*F(row[-1])))
    print("Small field tests",sorted(Counter(z[-2] for z in l if F(z[-1])>0).items()))
    roots={n:root_rows(n) for n in [4,6,7]}
    for i,v in roots.items():
        print("Root count",i,sum(x[2] for x in v),v)
    two=[binary(a,roots) for a in ("Tits","F4","E6","2E6","E7","E8")]
    rest=[special("3D4",2),special("G2",3)]
    print("One-sided rows",two)
    print("GAP bounds",rest)
    result=dict(tail=t,low=l,roots=roots,two=two,special=rest)
    Path("exceptional.json").write_text(json.dumps(result,separators=(",",":")).replace("],[","],\n[")+"\n",
                                       encoding="utf-8")


if __name__=="__main__":
    main()
