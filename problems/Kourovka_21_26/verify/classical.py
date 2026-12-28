"""Integral and rational tests for B, C and D in sections 85 onwards."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, gcd, prod
from pathlib import Path
import json

from type_a import pt, factors, fields, cycles, partitions, assignments, gl, multiply, polypow


def cutoff(h):
    if h < 4:
        return 7
    if h <= 10:
        return 5
    if h <= 12:
        return 4
    if h <= 16:
        return 3
    if h <= 30:
        return 2
    return 1


def field_tail(h):
    k = cutoff(h)
    q = 2**k
    M = 2**(2*h-1)*(q+1)**h
    if h >= 9:
        N = h*(h-1)
        i = 4 if h <= 12 else 5 if h <= 16 else 6 if h <= 30 else 9
        a = (2*h-i)//4
        z = F(2*(q+1),q**a)
        assert z <= F(1,2)
        small = ((1+z)**(2*h)-1)**2
        other = F(M*M,q**(i*(2*h-i)//2))
        cost = 6*h*k*(small+other)+F(2*k*M*M,q**(N//2))+F(6*k*M*M,q**N)
        assert cost < 1
        return [h,k,i,a,str(1-cost)]
    d = 4 if h >= 4 else 2
    A = 1/(1-F(1,q**2-1)-F(1,q**h))
    rho = (F(q-1,q)**h-F(4*d*(q+1)**(h-1),q**h))/(1+F(1,q**h))
    dim = h*(2*h+(-1 if h >= 4 else 1))
    J = 2**(h-1)*(q+1)**h
    C = 8*A*(1+F(1,q))**(h+1)
    if h == 2:
        two = C*(F((2*q+3)**2,q**4)+F(M*M,q**6))
    else:
        two = C*(F((h*(q+1)+1)**2,q**(2*h-1)) + F(M*M,q**(4*h-4)))
    odd = C*6*h*k*F(J*J,q**(4*h-(4 if h >= 4 else 2)))
    square = min(M*M, (8*(1+F(1,2**(k//2))))**(2*h)*q**h)
    field = 2*C*(F(square,q**(dim//2))+k*F(J*J,q**(2*dim//3)))
    trial = C*3*F(J*J,q**14) if h == 4 else 0
    color = 36*k*d*A*(F(1,q**h)+F(M*M,q**dim))
    margin = rho-two-odd-field-trial-color
    assert margin>0
    return [h,k,0,0,str(margin)]


@lru_cache(None)
def order(fam, h, q):
    """Order of the projective similitude group."""
    if fam in "BC":
        return q**(h*h)*prod(q**(2*i)-1 for i in range(1,h+1))
    return 2*q**(h*(h-1))*(q**h-(1 if fam == "+" else -1))*prod(q**(2*i)-1 for i in range(1,h))


def actual(n,q,s):
    """Full isometry group. s=0 symplectic, otherwise orthogonal sign."""
    if n == 0:
        return 1
    if n%2:
        assert s
        return 2*order("B",n//2,q)
    return order({-1:"-",1:"+",0:"C"}[s],n//2,q)


def N(n,s):
    return (n-1)**2//4 if s else n*n//4


def data(fam,h,q):
    n = 2*h+(fam=="B")
    s = {"B":1,"C":0,"+":1,"-":-1}[fam]
    d = gcd(q-1,2) if fam in "BC" else gcd(4,q**h-s)
    return n,s,d


def param(fam,h,q,r,f):
    n,s,d = data(fam,h,q)
    D = order(fam,h,q)
    S = D//(d if fam in "BC" else 2*d)
    J = (3 if (fam,h)==("+",4) else 2 if (fam,h,r)==("C",2,2) else 1)
    A = D*J*f
    u = q**N(n,s)
    assert u==pt(S,r)
    others = set(factors(2*J*f))
    for j in range(1,h+1):
        if j<h or fam in "BC":
            others.update(factors(q**j-1))
            others.update(factors(q**j+1))
        else:
            others.update(factors(q**h-s))
    others.discard(r)
    assert prod(pt(A,p) for p in others)*pt(A,r)==A
    return D,S,A,u,sorted(others)


def model(fam,h,q,p):
    """Sylow parameters on repeated blocks, and orthogonal correction."""
    if p == 2:
        delta = 1 if q%4 == 1 else -1
        c = pt(q-delta,2)
        opp = int(fam in "+-" and delta**h!=data(fam,h,q)[1])
        return 1,delta,c,h-opp,opp
    for e in range(1,h+1):
        if (q**(2*e)-1)%p == 0:
            eta = 1 if (q**e-1)%p == 0 else -1
            b = h//e
            if fam in "+-" and h%e==0 and eta**b!=data(fam,h,q)[1]:
                b -= 1
            return e,eta,pt(q**e-eta,p),b,0
    return 1,1,1,0,0


def polynomial(fam,h,q,p):
    e,eta,c,b,opp = model(fam,h,q,p)
    total = 1
    if p == 2:
        base = [1,0 if fam == "C" else c,1]
        size = 2*c
        a = [1,2,1] if opp else [1,1] if fam=="B" else [1]
        total = 4**opp
    else:
        base = [1]+[0]*(2*e-1)+[p-1]
        size = c
        a = [1]
    dim = 2*e
    while b:
        a = multiply(a,polypow(base,b%p))
        total *= size**(b%p)
        b //= p
        if b:
            base = polypow(base,p)
            base[dim*(p-1)] += (p-1)*size**(p-1)
            dim *= p
            size = p*size**p
    assert total==pt(order(fam,h,q),p)
    return a


def mid(fam,h,q,r,f):
    D,S,A,u,primes = param(fam,h,q,r,f)
    n,s,_ = data(fam,h,q)
    bad = F(0)
    W = 1
    for p in primes:
        L = pt(D,p)
        coeff = polynomial(fam,h,q,p)
        low = sum(F(x*x,q**(i*(n-i)//2)) for i,x in enumerate(coeff) if 0<i<h)
        bad += (low+F(L*L,q**(h*h//2)))/(p-1)
        if f%p == 0:
            bad += 2*F(L*L,q**(N(n,s)*(p-1)//p))
        W = max(W,pt(S,p)*pt(A,p))
    margin = 1-bad-F(6*W,u)
    return [fam,h,q,str(margin)]


def pairs(fam,h,q,p):
    """Odd prime. Counts of eigenvalue multisets in the isometry Sylow."""
    n,s,_ = data(fam,h,q)
    e,eta,c,b,opp = model(fam,h,q,p)
    t = (p-1)//(2*e)
    for g in range(1,b+1):
        for part in partitions(g,t):
            fixed = n-2*e*g
            m = assignments(part,t)
            cnt = 0
            for j,w in enumerate(cycles(b,p)):
                if j and (len(part)!=t or g+j>b or part[-1]<2*e*j):
                    continue
                den = factorial(b-g-j)*prod(factorial(x-2*e*j) for x in part)
                cnt += w*c**((p-1)*j)*(factorial(b-p*j)//den)*(2*e)**(g-(p-1)*j)
            C = actual(fixed,q,s*eta**g)*prod(gl(x,q**e,eta) for x in part)
            d = (2 if q%2==0 else 4) if (s and fixed<=1) else 1
            U = q**(N(fixed,s)+e*sum(x*(x-1)//2 for x in part))
            yield m,cnt,d*C,U


def twos(fam,h,q):
    """Projective involutions: positive, nonsquare positive, paired."""
    n,s,_ = data(fam,h,q)
    _,delta,c,b,opp = model(fam,h,q,2)
    a = polynomial(fam,h,q,2)
    for i in range(1,h+1):
        w = 2 if 2*i==n else 1
        assert a[i]%w == 0
        if s:
            C = max(actual(i,q,j)*actual(n-i,q,k) for j in (-1,1) for k in (-1,1))
        elif i%2:
            assert not a[i]
            continue
        else:
            C = actual(i,q,0)*actual(n-i,q,0)
        yield 1,a[i]//w,w*C,q**(N(i,s)+N(n-i,s))
    if n%2:
        return
    def lifts(fixed,other):
        a = sum(w*(2*c)**j*fixed**(b-2*j) for j,w in enumerate(cycles(b,2)))
        if opp:
            a *= other
        assert a%2==0
        return a//2
    z = lifts(c if s else 0,2)
    if z:
        C = max(actual(h,q*q,j) for j in (-1,1)) if s else actual(h,q*q,0)
        yield 1,z,(8 if s else 2)*C,q**(2*N(h,s))
    for j in (0,1):
        if s:
            z = lifts(2*(1-j),2*j)
        else:
            z = lifts(c+2*(1-j),0)
        yield 1,z,(8 if s else 2)*gl(h,q,delta*(-1)**j),q**(h*(h-1)//2)



def free(fam,h,q,r,f,b):
    _,_,d = data(fam,h,q)
    torus = (q-1)**(h-1)*(q+1 if fam=="-" else q-1)//d
    loss = 0
    if r == 2:
        if fam in "+-":
            loss = (q-1)**(h-1)
            if fam=="+" and f%2==0:
                v = 2**(f//2)
                loss += (v-1)**h+(v-1)**(h-1)*(v+1)
        elif f%2==0:
            loss = (2**(f//2)-1)**h
        elif h==2:
            loss = q-1
    else:
        trial = (fam,h,r)==("+",4,3)
        if trial:
            loss = (q-1)**2
        if f%r==0:
            v = r**(f//r)
            loss += (v-1)**(h-1)*(v+1 if fam=="-" else v-1)
            if trial:
                loss += 2*(q-1)*(v-1)
    cols = (max(0,torus-loss)+b-1)//b
    if r!=2 and (fam,h,q)!=("+",4,3):
        assert cols >= 2
    return cols


def small(fam,h,q,r,f):
    D,S,A,u,primes = param(fam,h,q,r,f)
    n,s,_ = data(fam,h,q)
    trial = (fam,h)==("+",4)
    iso = actual(n,q,s)
    b = pt(A//S,r)
    Dr = b*u*u
    W = max(pt(A,p)*pt(S,p) for p in primes)
    mx = max(pt(A,p) for p in primes)
    col = free(fam,h,q,r,f,b)
    reg = col*Dr
    assert reg<=S
    full = side = F(0)
    for p in primes:
        L = pt(D,p)
        total = 0
        raw = twos(fam,h,q) if p==2 else pairs(fam,h,q,p)
        for m,z,C,c in raw:
            total += m*z
            full += F(z*z*m*C,(p-1)*iso)
            side += F(z*z*m*c,(p-1)*u)
        assert total<L
        if p>2:
            assert total==sum(polynomial(fam,h,q,p))-1
        if f%p==0:
            v = r**(f//p)
            dim = N(n,s)
            U = order(fam,h,v) if fam in "BC" else order("-",h,v)
            # For C2(9), two values of the square sign, then mod out ±I.
            m = 6**2+16 if (fam,h,q,p)==("C",2,9,2) else L
            full += F(m*m*U,S)
            side += F(2*m*m*v**dim,u)
        if p==3 and trial:
            z = 3 if f%3==0 else 1
            full += F(z*L*L*2*q**14,S)
            side += F(z*L*L*q**6,u)
    vals = {"all": F(reg-6*max(W,Dr),S)-full}
    if r==2 or col>=2:
        vals["side"] = 1-side-(F(4*mx,u) if r==2 else F(6*W,Dr))
    start = reg-(2 if r==2 else 1)*Dr
    if start>0:
        vals["first"] = F(start,S)*(1-F(6*W,Dr))-full
    best = max(vals,key=vals.get)
    margin = vals[best]
    if margin<=0:
        best = "local"
    return [fam,h,q,col,Dr,W,mx,str(full),str(side),best,str(margin)]


def table():
    out = dict(tail=[],middle=[],small=[])
    for h in range(2,40):
        out["tail"].append(field_tail(h))
        for q,r,f in sorted(fields(2**cutoff(h))):
            for fam in "CB+-":
                if fam in "+-" and h<4:
                    continue
                if fam=="B" and (h<3 or r==2):
                    continue
                if h==2 and q==2:
                    continue
                if h>=10:
                    out["middle"].append(mid(fam,h,q,r,f))
                else:
                    out["small"].append(small(fam,h,q,r,f))
    return out


def main():
    result = table()
    failures = {tuple(x[:3]) for x in result["small"] if x[-2]=="local"}
    assert failures == {("C",2,3),("C",3,2),("B",3,3),("C",4,2),("+",4,2),
                        ("-",4,2),("+",4,3),("-",5,2)}
    for name,rows in result.items():
        live = [x for x in rows if x[-2]!="local"]
        low = min(live,key=lambda x:F(x[-1]))
        assert F(low[-1])>0
        print(name,len(rows),"minimum positive at",low[:2 if name=="tail" else 3],
              "floor in millionths",int(10**6*F(low[-1])))
    print("Small methods",sorted(Counter(x[-2] for x in result["small"]).items()))
    Path("classical.json").write_text(
        json.dumps(result,separators=(",",":")).replace("],[","],\n[")+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
