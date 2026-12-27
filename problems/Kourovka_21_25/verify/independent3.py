"""Third audit of Kourovka 21.25. No import, execution or parsing of candidate code.
Run python -B independent3.py [candidate_directory]. The input is data only.
Requires numpy and sympy. All decisions use integers or rational arithmetic.
"""
import json, sys, hashlib
from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import combinations_with_replacement as pairs
from math import comb, factorial, prod, gcd, isqrt
from pathlib import Path
import numpy as np
import sympy as sp

if not __debug__:
    raise SystemExit('Do not disable assertions')
src = (Path(sys.argv[1]) if len(sys.argv)>1 else
       Path(__file__).resolve().parent)
scale=10**6

def records(name):
    with (src/(name+'.jsonl')).open(encoding='utf8') as f:
        for line in f:
            yield json.loads(line)

@cache
def factors(n):
    # All components are small enough for deterministic primality checking.
    a={int(p):int(e) for p,e in sp.factorint(n).items()}
    assert prod(p**e for p,e in a.items())==n and all(p<2**64 and sp.isprime(p) for p in a)
    return a

def valpart(x,r):
    res=1
    while x%(res*r)==0:
        res*=r
    return res

def simple(h,n,q):
    m=n//2
    if h=='Sz':
        return q*q*(q-1)*(q*q+1)
    if h in ('L','U'):
        a=1 if h=='L' else -1
        top=q**comb(n,2)*prod(q**j-a**j for j in range(2,n+1))
        den=gcd(n,q-a)
    elif h in ('+','-'):
        end=q**m-(1 if h=='+' else -1)
        top=q**(m*(m-1))*end*prod(q**(2*j)-1 for j in range(1,m))
        den=gcd(4,end)
    else:
        assert h in ('B','S')
        top=q**(m*m)*prod(q**(2*j)-1 for j in range(1,m+1))
        den=gcd(2,q-1)
    assert top%den==0
    return top//den

@cache
def odd(h,n,q):
    m=n//2
    primes=set()
    for j in range(1,m+1):
        if h in ('-','+') and j==m:
            primes.update(factors(q**m-(1 if h=='+' else -1)))
        else:
            primes.update(factors(q**(2*j)-1))
    primes.discard(2)
    order=simple(h,n,q)
    for r in {*primes,2,*factors(q)}:
        order//=valpart(order,r)
    assert order==1
    return tuple(sorted(primes))

def allpairs(h,n,q):
    return set(pairs(odd(h,n,q),2))

def grid_check():
    g={}
    for row in records('grid'):
        h,n,q=row['spec']
        h={'D+':'+','D-':'-'}.get(h,h)
        N=simple(h,n,q)
        assert N==row['order'] and row['scope']=='all' and not row['unresolved']
        p=sorted(factors(N))
        data=row['certified']
        assert [tuple(c['primes']) for c in data]==list(pairs(p,2))
        assert all(prod(c['chain'])==N for c in data)
        assert (h,n,q) not in g
        g[h,n,q]=set(pairs(p,2))
    low={('S',4,q) for q in range(3,17) if len(factors(q))==1}
    low.update(('S',6,q) for q in (2,3,4,5))
    low.update(('B',7,q) for q in (3,5))
    low.update((h,8,q) for h in '+-' for q in (2,3,4))
    assert sum(len(g[x]) for x in low)==325
    assert {('L',2,q) for q in range(4,14) if len(factors(q))==1}<=g.keys()
    print('Grid orders, all prime pairs, stored chain products', len(g),sum(map(len,g.values())), 'low-rank subset',len(low),325)
    return g

@cache
def torus_exponent(d):
    # Reciprocity reduces the full field order to the norm-one torus order.
    Q=2**(d//2)+1
    assert Q<2**64
    return Q,prod(r**v for r,v in factors(Q).items()
                  if r>2*d+1 and sp.n_order(2,r)==d)

# Polynomial x^a mod P by binary squaring, with x represented by bit 1.
dilate=[sum((i>>j&1)<<(2*j) for j in range(8)) for i in range(256)]
def xpow(a,P,d):
    v=1
    for bit in bin(a)[2:]:
        w=0
        offset=0
        while v:
            w|=dilate[v&255]<<offset
            offset+=16
            v>>=8
        v=w
        if bit=='1':
            v<<=1
        while v.bit_length()>d:
            v^=P<<(v.bit_length()-d-1)
    return v

def binary_check():
    g={}
    polynomials=set()
    for name in ('large','orthogonal','rank7_binary'):
        count=0
        for row in records(name):
            if name=='large':
                m,r,i,s,j=row[:5]
                h='S'
            else:
                m,b,r,i,s,j=row[:6]
                h='+-'[b]
            key=h,2*m,2
            group=g.setdefault(key,set())
            assert r<=s and (r,s) not in group
            group.add((r,s))
            assert (i,j)==(ord4(r),ord4(s))
            if name=='rank7_binary':
                assert prod(row[-1])==simple(*key)
            else:
                P=row[-2]
                e=P.bit_length()-1
                assert m<e<=2*m and e%2==0 and P==int(bin(P)[:1:-1],2)
                polynomials.add(P)
            count+=1
        print(name,count)
    expected={('S',2*m,2) for m in range(7,41)}|{(h,2*m,2) for m in range(7,33) for h in '+-'}
    assert set(g)==expected
    for key in expected:
        assert g[key]==allpairs(*key),key
    for P in polynomials:
        e=P.bit_length()-1
        T,L=torus_exponent(e)
        assert xpow(T,P,e)==1 and xpow(T//L,P,e)!=1
    print('Distinct norm-one polynomials with large primitive factor',len(polynomials))
    return g

@cache
def ord4(r):
    return int(sp.n_order(4,r))

# Parameter generation by counting contributing cyclotomic factors in the order.
def possibilities(h,n):
    m=n//2
    for k in range(1,m+1):
        for eps in (-1,1):
            if eps==1 and k%2==0:
                continue
            t=sum(1 for j in range(1,m+1) if j%k==0 and
                  (j!=m or h in ('S','B') or eps**(j//k)==(1 if h=='+' else -1)))
            if t:
                yield (k,eps,t,n-2*k*t)

def subspaces(h,n,q,L):
    a=max(t[-1] for t in L)
    m=n//2
    if h=='S':
        line=R(q**(2*a),q**n)*(R(1,q-1)+R(2*q**m,q**m-1))
    elif q==2:
        assert m>=24
        line=R(3,4)
    else:
        line=R((q**a+q**(1+(a+1)//2))**2,(q-1)*(q**n-q**(n-m+1)-q))
    def fixed(u,j,iso):
        if not 0<=j<=u or (iso and 2*j>u) or (not iso and h=='S' and j%2):
            return 0,-1
        w=j*(u-j)-iso*comb(j,2)
        assert w>=0
        return (1 if j in (0,u) else 2+(q==2)*2)*q**w,w
    cost=R()
    for iso in (1,0):
        for d in range(m,0,-1):
            orbit=d*(n-d)-iso*comb(d+1,2)
            F=M=U=0
            for k,e,t,u in L:
                b=k*(2-iso)
                f,w=fixed(u,d,iso)
                F=max(F,f)
                assert w<=orbit
                if iso and e<0:
                    continue
                if b==d and (iso or e<0):
                    U=max(U,(1+iso)*t)
                ways=0
                for i in range(1,1+min(t,d//b)):
                    z,w=fixed(u,d-i*b,iso)
                    assert 2*w<=orbit
                    ways+=comb(t,i)*(1+iso)**i*z
                M=max(M,ways)
            cost+=R((4 if iso else 32)*(M*M+2*F*U),q**orbit)
    return line,cost

def counts(h,n,q,local,omit=False):
    if n>=32:
        return 6*n**5+n*q
    tau=len(sp.divisors(n))
    val=q+9+(3*n+1)//2+5*tau+3*(n-1).bit_length()+15*n+35
    if not omit:
        val+=2*n**3+36*n*n*(1+isqrt(n))+1988
    return n+(2 if local and h=='S' else 8)*val

def up(x):
    return -((-x*scale)//1)

def rootcharge(y,x,a):
    # Compute ceil(10^6*y*x^a) via an integer nth-root, no binary search on logs.
    if not y:
        return 0
    b,c=a.as_integer_ratio()
    z=scale*y
    assert 0<x<1 and z>0 and b>0
    if (z.numerator.bit_length()+1-z.denominator.bit_length())*c+(x.numerator.bit_length()+1-x.denominator.bit_length())*b<=0:
        return 1
    num=z.numerator**c*x.numerator**b
    den=z.denominator**c*x.denominator**b
    return 1+int(sp.integer_nthroot((num-1)//den,c)[0])

def charges(h,n,q,profiles,local):
    m=n//2
    extra=h=='+' or h=='-' and n%4==2 or h=='S' and n%4==0
    alpha=R(n-2,2*n)
    beta=alpha-R(1,n if h=='S' else n-2)
    exc=(4 if n==10 else 16)*extra
    special=(n,h)==(12,'-') and not local
    normal=unusual=0
    costs={}
    sigma=1 if h=='S' else -1
    def exponent(u):
        return u*(u+sigma)//2
    def upper(u):
        if h=='S' or not u:
            return R(q**exponent(u))
        return 2*q**exponent(u)*(1+(R(1,q**(u//2)) if u%2==0 else 0))
    if local:
        G=simple(h,n,q)
        idx=1 if h=='S' else 2*gcd(2,q-1)
        center=(gcd(2,q-1) if h=='S' else
                gcd(4,q**m-(1 if h=='+' else -1))//2 if h in '+-' and q%2 else 1)
        actual={}
        for r in odd(h,n,q):
            j=int(sp.n_order(q,r))
            k=j//gcd(2,j)
            e=1 if j%2 else -1
            prof,=[z for z in profiles if z[:2]==(k,e)]
            actual[r]=prof
        things=actual.items()
    else:
        G=R(q**exponent(n),8)
        things=enumerate(profiles)
    for r,(k,e,t,a) in things:
        omit=False
        if special and k==3:
            assert (t,a)==(1,6)
            continue
        if local:
            def res(i):
                u=n-2*k*i
                j=u//2
                if not u:
                    full=1
                elif h in ('B','S'):
                    full=(1+(h=='B'))*q**(j*j)*prod(q**(2*b)-1 for b in range(1,j+1))
                else:
                    sign=(1 if h=='+' else -1)*e**i
                    full=2*q**(j*(j-1))*(q**j-sign)*prod(q**(2*b)-1 for b in range(1,j))
                return R(full,center*(idx if u>=3 else 1))
            P=valpart(G,r)
            assert P==valpart(q**k-e,r)**t*valpart(factorial(t),r)
            Y=res(t)*factorial(t)*(2*k*(q**k-e))**t/P
            X=min(res(i)*q**(k*comb(i,2))*prod(q**(k*j)-e**j for j in range(1,i+1))
                  for i in range(1,t+1))
            omit=(h,n,q,r) in (('-',16,3,41),('-',16,4,257))
            if omit:
                assert G%(factorial(r)//2) and G%71
        else:
            Y=upper(a)*factorial(t)*R(2*k*(q**k+(e<0)),2*k+1)**t
            X,dx=min((upper(n-2*i*k)*q**(k*i*i)*(1+(e<0)),
                      exponent(n-2*i*k)+k*i*i-exponent(n)) for i in range(1,t+1))
            dy=exponent(a)+k*t
            assert dy+1+alpha*dx<=0 and (not extra or dy+beta*dx<=0)
        x=rootcharge(Y*counts(h,n,q,local,omit),X/G,alpha)
        v=rootcharge(Y*exc,X/G,beta)
        normal=max(x,normal)
        unusual=max(v,unusual)
        costs[r]=R(x+v,scale)
    normal=R(normal,scale)
    if special:
        short=counts(h,n,q,False,True)
        rem=counts(h,n,q,False)-short
        normal=max(normal,R(3*short,q*q)+R(16*10**54*rem,q**30))
    return normal,R(unusual,scale),costs,set(actual.values()) if local else profiles

def partition(grid,binary):
    stored=json.loads((src/'coverage.json').read_text())
    cut={(8,'S'):23,(9,'B'):19,(10,'S'):32,(10,'+'):29,(10,'-'):29,
         (11,'B'):32,(12,'S'):4,(12,'+'):5,(12,'-'):128,(13,'B'):5,
         (14,'S'):5,(14,'+'):4,(14,'-'):4,(15,'B'):5,(16,'-'):11,(20,'-'):4}
    tails,local,left=[],[],set()
    nb=via=0
    for n in range(8,96):
        for h in ('B' if n%2 else ('S' if n==8 else 'S+-')):
            Q=2 if n%2==0 and n>=48 else cut.get((n,h),3)
            L=set(possibilities(h,n))
            x,y,_,_=charges(h,n,Q,L,False)
            u,v=subspaces(h,n,Q,L)
            assert x+y+u+v<1
            row=[n,h,Q,len(L),*map(up,(x,y,u,v,x+y+u+v))]
            assert row==stored['tails'][len(tails)],(row,stored['tails'][len(tails)])
            tails.append(row)
            if Q>2 and h!='B':
                key=h,n,2
                demand=allpairs(*key)
                assert demand<=grid.get(key,binary.get(key,set()))
                nb+=len(demand)
            for q in range(3,Q):
                if len(factors(q))!=1 or h=='B' and not q%2:
                    continue
                x,y,c,Lq=charges(h,n,q,L,True)
                u,v=subspaces(h,n,q,Lq)
                gap=1-u-v
                failed={(r,s) for r,s in allpairs(h,n,q) if gap<=0 or c[r]*c[s]>=gap**2}
                via+=len(failed & grid.get((h,n,q),set()))
                left.update((n,h,q,r,s) for r,s in failed-grid.get((h,n,q),set()))
                row=[n,h,q,len(c),comb(len(c)+1,2),len(failed),up(x+y+u+v)]
                assert row==stored['local'][len(local)],(row,stored['local'][len(local)])
                local.append(row)
    assert tails==stored['tails'] and local==stored['local']
    assert sorted(left)==sorted(tuple(t) for t in stored['targets'])
    print('Tails, profiles, worst',len(tails),sum(t[3] for t in tails),max(tails,key=lambda t:t[-1]))
    print('Binary overlap, local groups, local pairs, local successes, grid, matrix',
          nb,len(local),sum(t[4] for t in local),sum(t[4]-t[5] for t in local),via,len(left))
    return left


class Arithmetic:
    """Use irreducibility in F_p[x] to choose the basis. Build multiplication by Horner."""
    def __init__(self,q):
        (p,f),=factors(q).items()
        self.q,self.p,self.f=q,p,f
        values=np.arange(q)
        digits=lambda v: [(v//p**j)%p for j in range(f)]
        self.add=sum((a[:,None]+a)%p*p**j for j,a in enumerate(digits(values)))
        self.neg=sum((-a)%p*p**j for j,a in enumerate(digits(values)))
        if f==1:
            self.mul=np.outer(values,values)%p
        else:
            X=sp.Symbol('X')
            for index in range(1,q):
                pol=X**f+sum(i*X**j for j,i in enumerate(digits(index)))
                if sp.Poly(pol,X,modulus=p).is_irreducible:
                    break
            else:
                raise AssertionError(q)
            times=lambda a,b:sum((d*b)%p*p**j for j,d in enumerate(digits(a)))
            shift=self.add[(values*p)%q,times(index,-(values*p//q))]
            self.mul=np.zeros((q,q),dtype=int)
            for coeff in reversed(digits(values)):
                self.mul=self.add[shift[self.mul],times(values,coeff[:,None])]
        self.inv=np.argmax(self.mul==1,axis=1)
        assert all(self.mul[j,self.inv[j]]==1 for j in range(1,q))

    def mat(self,A,B):
        if self.f==1:
            return (A@B)%self.q
        x=self.mul[A[...,None],B]
        if self.p==2:
            return np.bitwise_xor.reduce(x,axis=-2)
        z=0
        for i in range(x.shape[-2]):
            z=self.add[z,x[...,i,:]]
        return z

    def power(self,A,j):
        z=np.eye(len(A),dtype=int)
        for b in bin(j)[2:]:
            z=self.mat(z,z)
            if b=='1':
                z=self.mat(z,A)
        return z

    def eliminate(self,C):
        """Row reduce, retaining only nonzero rows."""
        rows=np.asarray(C,dtype=int).copy()
        pivots=[]
        for j in range(rows.shape[1]):
            t=len(pivots)
            non=np.flatnonzero(rows[t:,j])
            if not len(non):
                continue
            i=t+non[0]
            rows[[i,t]]=rows[[t,i]]
            z=self.mul[rows[t],self.inv[rows[t,j]]]
            rows=self.add[rows,self.mul[self.neg[rows[:,j,None]],z]]
            rows[t]=z
            pivots.append(j)
        return rows[:len(pivots)],pivots

    def cyclic(self,A,B,Y):
        # A commuting endomorphism is determined by its value on v. Find all
        # consistency relations on that value using an orbit basis through v.
        n=len(A)
        I=np.eye(n,dtype=int)
        D=self.add[Y,self.neg[I]]
        assert len(self.eliminate(D)[0])==8
        v=D[:,[np.where(np.any(D,axis=0))[0][-1]]]
        U=v
        ops=[I]
        for T in ops:
            if len(ops)==n:
                break
            for g in (B,A):
                H=self.mat(g,T)
                W=np.hstack([U,self.mat(H,v)])
                if len(self.eliminate(W)[0])==W.shape[1]:
                    U=W
                    ops.append(H)
        assert len(ops)==n
        inv=self.eliminate(np.hstack([U,I]))[0][:,n:]
        assert np.array_equal(self.mat(inv,U),I)
        relations=[]
        for g in (B,A):
            C=self.mat(inv,self.mat(g,U))
            combos=self.mat(C.T,np.asarray(ops).reshape(n,-1)).reshape(n,n,n)
            left=np.asarray([self.mat(g,T) for T in ops])
            relations.extend(self.add[left,self.neg[combos]])
        rel=np.vstack(relations)
        assert not self.mat(rel,v).any() and len(self.eliminate(rel)[0])==n-1

    def test(self,item):
        n,h,q,r,s,aa,bb,word,l,d,_=item
        A,B=np.asarray(aa),np.asarray(bb)
        assert 8<=n<=12 and self.q==q and d>0 and set(word)<=set('AB')
        assert sp.isprime(l) and l>17 and sp.n_order(self.p,l)==8*self.f
        assert sp.n_order(q,l)==8 and gcd(n,8) in (1,2,4,8)
        assert (r,s) in allpairs(h,n,q)
        D=np.zeros((n,n),dtype=int)
        for i in range(1,n,2):
            D[i-1,i]=1
        if h=='B':
            D[-1,-1]=1
        if h=='-':
            Z=np.arange(q)
            exclude=set(self.neg[self.add[self.mul[Z,Z],Z]])
            D[-2,-2]=1
            D[-1,-1]=min(set(range(q))-exclude)
        J=self.add[D,self.neg[D.T] if h=='S' else D.T]
        I=np.eye(n,dtype=int)
        assert len(self.eliminate(J)[0])==n
        constraints=[]
        for V,t in ((A,r),(B,s)):
            assert V.shape==(n,n) and V.dtype.kind in 'iu' and V.min()>=0 and V.max()<q
            assert not np.array_equal(V,I) and np.array_equal(self.power(V,t),I)
            assert np.array_equal(self.mat(self.mat(V.T,J),V),J)
            residual=self.add[self.mat(self.mat(V.T,D),V),self.neg[D]].diagonal()
            if h!='S':
                assert not residual.any()
            elif self.p==2:
                constraints.append(np.column_stack((self.add[self.mul[V,V].T,I],residual)))
        if constraints:
            # Last pivot on augmented constant column means 0 = 1.
            assert self.eliminate(np.vstack(constraints))[1][-1]==n
        W=I
        for letter in reversed(word):
            W=self.mat(A if letter=='A' else B,W)
        Y=self.power(W,d)
        assert np.array_equal(self.power(Y,l),I)
        self.cyclic(A,B,Y)

def matrices(demand):
    fields={}
    total=0
    for row in records('matrix_cert'):
        tag=tuple(row[:5])
        demand.remove(tag)
        q=tag[2]
        if q not in fields:
            fields[q]=Arithmetic(q)
        fields[q].test(row)
        total+=1
    assert not demand
    print('Order, forms, ppd, span, cyclic commutant, refinement checks',total,'fields',len(fields))


def type_A(grid):
    expected=set()
    for h in 'LU':
        for n,Q in ((2,32),(3,17),(4,5),(5,2),(6,2),(7,2)):
            for q in range(2,Q+1):
                if len(factors(q))>1 or (n==2 and (h=='U' or q<4)) or (h,n,q)==('U',3,2):
                    continue
                expected.add((h,n,q))
    assert expected<=grid.keys(),expected-grid.keys()
    for n in range(3,513):
        for e in range(2,n+1):
            t=(n+2*e-1)//(2*e)
            c=n-e*t
            assert 0<=2*c<=n and 2*t<=n and (e!=2 or c>0)
            if n%e==0 and e<n:
                assert c>=e
        t=(n+3)//4
        assert 0<n-2*t<=n//2
        if n>=9 and n%6==3:
            t+=int(t%3==0)
            assert 0<n-2*t<=n//2 and t%3
        for b in factors(n):
            if b==2 or b==n:
                continue
            m=n//b
            assert 1+m<n-1
            for d in sp.divisors(b-1):
                if d>1:
                    assert 1+m//d<n//d
    for n,q in ((3,19),(5,3),(11,2)):
        assert R((n-1)**2,q**(n-1))<=R(16,81)
        assert (q-1)*q**(n*n)>24*(q+1)**(2*n)*n*((q**n-1)//(q-1))
        assert (q**n+1)//(q+1)>n*n+1
    assert 1-3*R(16,81)/(1-R(9,32))>R(1,6)
    for a in range(1,513):
        assert 8*a*a<=9*2**a
    for p in (2,3):
        for a in range(3,100,2):
            q=p**a
            x,y=q+1-isqrt(p*q),q+1+isqrt(p*q)
            assert gcd(x,y)==gcd(x*y,2*p*(q-1)*(q+1 if p==3 else 1))==1
            for b in factors(a):
                u=p**(a//b)
                small=u*u+1-(p==3)*u
                assert small<x or (p,a,b,small,x)==(2,3,3,5,5)
    print('Type A mandatory grid groups',len(expected),'block tests through 512, Suzuki/Ree all prime-index subfields through exponent 99')

def low_bounds():
    q=sp.Symbol('q')
    # Sum with both signed degree-three terms. Certify positivity uniformly
    # by shifting the independent variable to the left endpoint.
    gl=2*q**3*(q-1)*(q**2-1)*(q**3-1)
    gu=2*q**3*(q+1)*(q**2-1)*(q**3+1)
    cubic=3*q**3*(q**6-1)
    total=6*(q**3-q)**3+gl+gu+cubic+2*q**6+q**3
    shifted=sp.Poly((13*q**9-total).subs(q,q+7),q)
    assert all(z>=0 for z in shifted.all_coeffs()) and shifted.eval(0)>0
    assert cubic.subs(q,7)>3*7**6
    print('Sp6 cubic at 7, incorrect bound, shifted slack coefficients',
          cubic.subs(q,7),3*7**6,shifted.all_coeffs())
    q=7
    A=R((q+1)**2,q**5)+R(12**2,q**7)+R(8**2,q**6)+R(6**2,q**8)
    A+=R(2*q**4,q**6-q**3)+R(4*(q*q+q+1)**2*(1+q**4),q**10)+R(36,q**12)
    B=R(20,9*q**21)*(2*q**14*R(6*(q**3+1),7)**2+9*q**6*(4*q**11+13*q**9)+q**10*(4*q**8+10**7))
    assert A+B<R(7,10)
    print('B3/C3 repaired endpoint',A+B)
    q=17
    C=R(32,q**3)+R(768,q**4)+R((q+1)**4*(9*q**5+6*q**4+q**3+20000),2*simple('S',4,q))
    assert C<R(3,4)
    q=5
    M=16*q**15+80*q**14+128*q**13+1200*q**12+128*q**11+208*q**9+211*10**10
    plus=3*sum(subspaces('+',8,q,set(possibilities('+',8))))+R(21,10)**2*R(20*M,9*q**20)
    old_line,_=subspaces('-',8,q,set(possibilities('-',8)))
    minus=old_line+R(4*(12*(q+1)**2+36),q**6)+R(4*(72**2+128**2),q**9)
    minus+=32*(R(6*1250+9,q**12)+R(900,q**15)+R(38,q**16))
    minus+=R(20*(2*q**26+8*q**24+242*q**20),9*q**28)
    assert plus<R(9,10) and minus<R(4,5)
    print('C2 at 17 and D4 plus/minus at 5',C,plus,minus)
    n=96
    assert 3*100*n**6*2<2**(n*n//64)
    assert 1024*n*(R(2*n,2**(n//2))+R(1,2**(n//4)))<R(1,100)
    lo,hi=R(98,100),R(102,100)
    assert hi-lo/3+hi/21<R(3,4) and hi-lo/6+hi/84<R(88,100)
    assert R(4,2**12)+R(32,2**24)<R(1,1000)
    print('Large-rank n=96 charges, binary frames and u=24 error margin passed')

def exceptional():
    for q,orders,Y,target in (
          (3,[1344,1092,1512],{7:6,13:6},R(335,1404)),
          (4,[12096,1092,604800],{3:16,5:12,7:18,13:6},R(79173,83200)),
          (5,[1344,12096,1092,504],{3:16,7:18,31:6},R(82611,1937500))):
        G=q**6*(q**6-1)*(q*q-1)
        assert set(Y)==set(factors(G))-{2,*factors(q)}
        orders += [G//sum(q**j for j in range(6))]*2+[q*q*(q*q-1)**2]
        orders += [2*simple(h,3,q)*gcd(3,q-(1 if h=='L' else -1)) for h in 'LU']*(1+(q==3))
        costs={r:R(y*y*sum(o for o in orders if o%valpart(G,r)==0),G) for r,y in Y.items()}
        assert max(costs.values())==target and costs[7]==target
        if q==5:
            assert costs[3]==R(16256,484375)<costs[7]
        print('G2',q,str(costs))
    t=17971200
    locals_={3:[(11232,8)]*2,5:[(7800,12),(1200,48)],13:[(11232,6)]*2+[(7800,2)]}
    for r,ans in [(3,R(1,800)),(5,R(35,4992)),(13,R(33,6400))]:
        y=max(z for _,z in locals_[r])
        assert sum(R(m*y*y,t*z*z) for m,z in locals_[r])==ans
    q=8
    ree=R(121*q**4*(2*q**16+q**15+8*q**8+8*q**10+1000*q*q+6552),q**21*(q-1)*(q**4-1))
    assert ree<R(1,100)
    g=2**24*prod(2**i-1 for i in [2,6,8,12])
    ms=[2**15*simple('S',6,2),2**20*6*simple('L',3,2),simple('S',8,2),6*simple('+',8,2),
        3*2**12*(2**8+2**4+1)*63*3]*2+[2*168**2,2*216**2,2*t,4*simple('L',4,3)]
    assert all(g%m==0 for m in ms)
    f4=[R(y*y*sum(o for o in ms if o%valpart(g,r)==0),g) for r,y in [(3,128),(5,96),(7,72),(13,12),(17,8)]]
    assert max(f4)==R(35041,129948)
    print('Tits 3/5/13, Ree at 8, F4(2) worst',ree,max(f4))
    flags=lambda *pairs:sum(R(a*a,2**b) for a,b in pairs)
    e6=max(flags((27,16),(27,16),(72,21),(216,25),(216,25),(720,29)),
           flags((72,21),(270,24),(720,29),(2160,31)))
    c6=R(5*(3*2**52+8*2**46+2040*2**39),2**78)
    b6=[e6+c6*(27*64)**2,9*e6+c6*(3*256)**2]
    e7=flags((56,27),(126,33),(576,42),(756,42),(2016,47),(4032,50),(10080,53))
    b7=729*e7+(R(48*504,2**54)+R(2*10**6,2**63))*(18*2**13)**2
    b8=(R(52,2**57)+R(360*8*61,7*2**62))*(200*2**14)**2
    assert max(b6)<R(4,5) and max(b7,b8)<R(1,10)
    print('E6 two costs, E7, E8',*b6,b7,b8)

def main():
    grid=grid_check()
    type_A(grid)
    low_bounds()
    exceptional()
    binary=binary_check()
    demand=partition(grid,binary)
    tags={(h,n,q,r,s) for book in (grid,binary) for (h,n,q),v in book.items() for r,s in v}
    assert len(tags)==sum(len(v) for d in (grid,binary) for v in d.values())
    tags.update((h,n,q,r,s) for n,h,q,r,s in demand)
    k=len(tags),len({z[:3] for z in tags}),sum(z[3]==z[4] for z in tags)
    print('Distinct keys, models, repeated primes',k)
    assert k==(76969,322,4158)
    matrices(demand)
    print('PASS. These are checks of data and arithmetic, not of the external classifications.')

if __name__=='__main__':
    main()

