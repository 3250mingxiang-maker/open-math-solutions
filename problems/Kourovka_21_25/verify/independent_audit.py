"""Independent referee checks. Python 3.12, NumPy and SymPy only.
Run python -B independent_audit.py (or select sections on the command line).
Reads the local data. No candidate module, verifier function, precomputed
field or pickled object is imported. External group structure remains an input.
"""
import itertools as it, json, sys, re
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from math import gcd, prod, factorial, comb, isqrt, lcm
from fractions import Fraction as F
import numpy as np
import sympy as sp
from sympy.polys.galoistools import gf_irreducible_p
from sympy.polys.domains import ZZ

if not __debug__:
    raise RuntimeError('Do not optimize away checks')
root=Path(__file__).resolve().parent
D=root
def read(name):
    return [json.loads(x) for x in (D/(name+'.jsonl')).read_text().splitlines()]
@cache
def fac(x):
    assert x>=1
    v={int(p):int(a) for p,a in sp.factorint(x).items()}
    assert prod(p**a for p,a in v.items())==x
    assert all(p<2**64 and sp.isprime(p) for p in v)
    return v
def part(x,p):
    assert x
    a=1
    while x%(a*p)==0:a*=p
    return a
def pp(x):return len(fac(x))==1
def pairs(S):return set(it.combinations_with_replacement(sorted(S),2))
def cross(n,h,q):
    return set(fac(order(n,h,q)))-{2,*fac(q)}
def order(n,h,q):
    m=n//2
    if h in ('L','U'):
        e=1 if h=='L' else -1
        gl=prod(q**j*(q**(n-j)-e**(n-j)) for j in range(n))
        return gl//((q-e)*gcd(q-e,n))
    if h=='Sz':return (q*q+1)*q*q*(q-1)
    s=prod(q**(2*j-1)*(q**(2*j)-1) for j in range(1,m+1))
    if h in ('S','B'):return s//gcd(q-1,2)
    assert h in ('+','-')
    e=1 if h=='+' else -1
    return s//(q**m*(q**m+e)*gcd(q**m-e,4))

# Alternative finite field arithmetic. Choose the modulus by the Rabin
# irreducibility criterion in SymPy. Multiply via additive digit tables and
# the log/antilog cycle of a primitive field element, checked exhaustively.
@cache
def field(q):
    (p,f),=fac(q).items()
    if f==1:
        x=np.arange(p)
        return (x[:,None]+x)%p,(x[:,None]*x)%p,(-x)%p
    def coef(i):return [(i//p**j)%p for j in range(f)]
    def pack(v):return sum((a%p)*p**j for j,a in enumerate(v))
    m=next(coef(i) for i in range(1,q) if gf_irreducible_p([1]+coef(i)[::-1],p,ZZ))
    def multiply(a,b):
        v=[0]*f
        for i in coef(b)[::-1]:
            top=v[-1]
            v=[(u+i*t-top*l)%p for u,t,l in zip([0]+v[:-1],coef(a),m)]
        return pack(v)
    for u in range(2,q):
        cycle=[1]
        for _ in range(q-2):cycle.append(multiply(cycle[-1],u))
        if len(set(cycle))==q-1:break
    assert set(cycle)==set(range(1,q)) and multiply(cycle[-1],u)==1
    M=np.zeros((q,q),dtype=int)
    for j,t in enumerate(cycle):M[t,cycle]=cycle[j:]+cycle[:j]
    coords=np.array(list(map(coef,range(q))))
    A=((coords[:,None]+coords)%p)@(p**np.arange(f))
    neg=((-coords)%p)@(p**np.arange(f))
    return A,M,neg

def matrix():
    data=read('matrix_cert')
    assert len(data)==436
    stats=Counter()
    for n,h,q,r,s,U,V,word,ell,e,_ in data:
        p,f=next(iter(fac(q).items()))
        assert h in ('S','B','+','-') and 8<=n<=12 and (h=='B')==(n%2==1)
        assert {r,s}<=cross(n,h,q) and sp.isprime(ell) and ell>17
        assert sp.n_order(p,ell)==8*f and sp.n_order(q,ell)==8 and e>0
        plus,mul,neg=field(q)
        inv=np.argmax(mul==1,axis=1)
        one=np.identity(n,dtype=int)
        def mm(X,Y):
            if f==1:return X@Y%p
            z=0
            for i in range(n):z=plus[z,mul[X[:,i,None],Y[i,:]]]
            return z
        def power(X,k):
            # Left-to-right
            z=one
            for b in bin(k)[2:]:
                z=mm(z,z)
                if b=='1':z=mm(z,X)
            return z
        def rank(R):
            B=np.array(R,dtype=int)
            i=0
            for j in reversed(range(B.shape[1])):
                if i==len(B):break
                k=i+int(B[i:,j].argmax())
                if not B[k,j]:continue
                B[[i,k]]=B[[k,i]]
                row=mul[inv[B[i,j]],B[i,:j+1]]
                T=B[i+1:,:j+1]
                T[:]=plus[T,mul[neg[T[:,j,None]],row]]
                i+=1
            return i
        Q=np.zeros_like(one)
        for j in range(1,n,2):Q[j,j-1]=1
        if h=='B':Q[-1,-1]=1
        if h=='-':
            Q[-2,-2]=1
            Q[-1,-1]=next(d for d in range(1,q) if all(plus[plus[mul[t,t],t],d] for t in range(q)))
        J=plus[Q,neg[Q.T] if h=='S' else Q.T]
        assert rank(J)==n
        a,b=map(np.array,[U,V])
        constraints=[]
        for X,l in [(a,r),(b,s)]:
            assert X.shape==(n,n) and X.dtype.kind in 'iu' and X.min()>=0 and X.max()<q
            assert (X!=one).any() and (power(X,l)==one).all()
            assert (mm(mm(X.T,J),X)==J).all()
            quad=np.diag(mm(mm(X.T,Q),X))
            if h!='S':assert (quad==np.diag(Q)).all()
            elif p==2:constraints.extend(np.c_[plus[one,mul[X.T,X.T]],quad])
        if constraints:assert rank(constraints)>rank(np.array(constraints)[:,:-1])
        assert word and set(word)<={'A','B'}
        w=one
        for ch in reversed(word):w=mm(a if ch=='A' else b,w)
        y=power(w,e)
        assert (power(y,ell)==one).all() and rank(plus[y,neg[one]])==8
        # Stronger independent check. Span actual (reduced) word matrices
        # in End(V) rather than test one orbit and solve a commutant system.
        # Add products only for independent word matrices. Stop at dim n^2.
        piv={}
        queue=[one]
        for X in queue:
            v=X.ravel().copy()
            while v.any():
                j=int(np.argmax(v!=0))
                if j not in piv:
                    piv[j]=mul[inv[v[j]],v]
                    queue.extend([mm(a,X),mm(b,X)])
                    break
                v=plus[v,mul[neg[v[j]],piv[j]]]
            if len(piv)==n*n:break
        assert len(piv)==n*n,(n,h,q,r,s,len(piv))
        stats[n,h]+=1
    print('All matrix pairs span the full matrix algebra. Word, form, order and field tests passed.',dict(stats),flush=True)

def dataset():
    seen=set()
    grid=read('grid')
    def add(n,h,q,r,s):
        assert r<=s and (n,h,q,r,s) not in seen
        seen.add((n,h,q,r,s))
    for row in grid:
        h,n,q=row['spec']
        h=h.removeprefix('D')
        g=order(n,h,q)
        assert row['order']==g and row['scope']=='all' and not row['unresolved']
        assert pairs(fac(g))=={tuple(t['primes']) for t in row['certified']}
        for t in row['certified']:
            assert prod(t['chain'])==g and t['chain'][0]==row['degree']
            add(n,h,q,*t['primes'])
    small=set()
    for n,Q in [(2,32),(3,17),(4,5),(5,2),(6,2),(7,2)]:
        for h in ('L','U'):
            for q in range(2,Q+1):
                if not pp(q) or (n==2 and (q<4 or h=='U')) or (h,n,q)==('U',3,2):continue
                small.add((n,h,q))
    for n,h,Q in [(4,'S',16),(6,'S',5),(7,'B',5),(8,'+',4),(8,'-',4)]:
        small.update((n,h,q) for q in range(2,Q+1) if pp(q) and not (n==4 and q==2 or h=='B' and q%2==0))
    assert all((n,h,q,r,s) in seen for n,h,q in small for r,s in pairs(fac(order(n,h,q))))
    print('Grid',len(grid),len(seen),'including all',len(small),'small classical models')
    cnt=Counter()
    for t in ['large','orthogonal','rank7_binary']:
        by=defaultdict(set)
        for row in read(t):
            if t=='large':m,r,k,s,j=row[:5];h='S'
            else:m,b,r,k,s,j=row[:6];h='+-'[b]
            assert sp.n_order(4,r)==k and sp.n_order(4,s)==j
            by[m,h].add((r,s))
            add(2*m,h,2,r,s)
            if t!='rank7_binary':
                u,i,P=row[-4:-1]
                assert 1<=i<=u<=8 and m<P.bit_length()-1<=2*m
                cnt[P]+=1
        ms=range(7,41) if t=='large' else (range(8,33) if t=='orthogonal' else [7])
        assert set(by)==set(it.product(ms,'S' if t=='large' else '+-'))
        for (m,h),got in by.items():
            indices=range(1,m+1 if h=='S' else m)
            primes=set().union(*(fac(4**i-1) for i in indices))
            if h!='S':primes.update(fac(2**m-(1 if h=='+' else -1)))
            assert pairs(primes)==got
    for row in read('matrix_cert'):add(*row[:5])
    counts=len(seen),len({a[:3] for a in seen}),sum(r==s for *_,r,s in seen)
    assert counts==(76969,322,4158)
    print('Unique keys/models/diagonals',counts,'long polynomials',len(cnt),'uses',sum(cnt.values()),flush=True)
    return seen,cnt

# Kill every prime power of 2^e-1 EXCEPT those belonging to primes
# l > 2e+1 with ord_l(2)=e. A surviving root automatically has degree e.
# Check X^(2^e-1) = 1 too, to exclude nilpotent artifacts if P were reducible.
@cache
def exponent(e):
    n=2**e-1
    large=prod(r**b for r,b in fac(n).items() if r>2*e+1 and sp.n_order(2,r)==e)
    assert large>1
    return n//large
EXPAND=[sum(((v>>i)&1)<<(2*i) for i in range(8)) for v in range(256)]
def binpower(P,k):
    e=P.bit_length()-1
    z=1
    for bit in bin(k)[2:]:
        z=sum(EXPAND[b]<<(16*j) for j,b in enumerate(z.to_bytes((e+7)//8,'little')))
        if bit=='1':z<<=1
        while z.bit_length()>e:z^=P<<(z.bit_length()-e-1)
    return z
def binary():
    _,cnt=dataset()
    for P in cnt:
        e=P.bit_length()-1
        assert binpower(P,2**e-1)==1 and binpower(P,exponent(e))!=1,P
    print('Every binary long factor supplies a single large primitive prime (no composite version needed).',flush=True)


def maxclasses(n,q,omit=False,sym=False):
    if n>=32:return 6*n**5+n*q
    alt=2*n**3+36*n*n*(isqrt(n)+1)
    geom=(3*n+1)//2+5*int(sp.divisor_count(n))+3*(n-1).bit_length()+9+q
    return n+(2 if sym else 8)*(geom+15*n+35+(0 if omit else alt+1988))
def excess(n,h):
    # Include all compatible GL/GU types and both compatible Sp exceptions.
    anyextra=(h=='S' and n%4==0) or h=='+' or (h=='-' and n%4==2)
    return (4 if n==10 else 16) if anyextra else 0
def profiles(n,h):
    # Read multiplicities off the order degrees rather than correcting floor(m/k).
    m=n//2
    for k in range(1,m+1):
        for e in (1,-1):
            if e==1 and not k%2:continue
            last=int(m%k==0 and (h in 'SB' or e**(m//k)==(1 if h=='+' else -1)))
            t=(m-1)//k+last
            if t:yield k,e,t,n-2*k*t
def space_cost(n,h,q,ps,refine=False):
    # Shuffle generating polynomials for independently chosen constituents.
    # Table entries are max counts, including the trivial-action contribution.
    m=n//2
    total=F(0)
    for iso in (False,True):
        fixed=[0]*(m+1); move=fixed.copy(); irr=fixed.copy()
        for k,e,t,a in ps:
            A=[0]*(m+1)
            for j in range(min(a,m)+1):
                if (iso and 2*j>a) or (h=='S' and not iso and j%2):continue
                deg=j*(a-j)-int(iso)*comb(j,2)
                const=1 if j in (0,a) else (2 if q>2 else 4)
                A[j]=const*q**deg
                fixed[j]=max(fixed[j],A[j])
            if iso and e==-1:continue
            step=k if iso else 2*k
            mult=2 if iso else 1
            if (iso or e==-1) and step<=m:irr[step]=max(irr[step],t*mult)
            B=A.copy()
            for _ in range(t):
                for j in range(m,step-1,-1):B[j]+=mult*B[j-step]
            for j in range(1,m+1):move[j]=max(move[j],B[j]-A[j])
            for j in range(m+1):
                for z in range(0,j+1,step):
                    v=j-z
                    if not A[v]:continue
                    assert (2 if z>0 else 1)*(v*(a-v)-iso*comb(v,2))<=j*(n-j)-iso*comb(j+1,2)
        for j in range(1,m+1):
            if refine and iso and j==4:continue
            if refine and iso and j==1:fixed[1]=(q+1)**2
            total+=F((4 if iso else 32)*(move[j]**2+2*fixed[j]*irr[j]),q**(j*(n-j)-iso*comb(j+1,2)))
    a=max(p[-1] for p in ps)
    if h=='S':
        lines=(F(1,q-1)+F(2*q**m,q**m-1))*q**(2*a)/q**n
    elif q==2:
        assert n>=48
        lines=F(3,4)
    else:
        lines=F((q**a+q**(1+(a+1)//2))**2,(q-1)*(q**n-q**(n-m+1)-q))
    return lines,total

def ceil6(x):return -((-x*10**6)//1)
def radical(c,x,e):
    # Take integer nth root after division, with a proved one-sided bound.
    y=c*10**6
    u,v=e.numerator,e.denominator
    def upper(z):return z.numerator.bit_length()-z.denominator.bit_length()+1
    if v*upper(y)+u*upper(x)<=0:return F(1,10**6)
    a=y.numerator**v*x.numerator**u
    b=y.denominator**v*x.denominator**u
    j,exact=sp.integer_nthroot(a//b,v)
    j+=int(not exact or a%b!=0)
    assert (j-1)**v*b<a<=j**v*b
    return F(j,10**6)
def nonspace(n,h,q,pr,local=None):
    k,e,t,a=pr
    sy=h=='S'
    dim=lambda n:n*(n+(1 if sy else -1))//2
    def iso(u,i):
        if not u:return 1
        if local is None:
            c=1 if sy else (2 if u%2 else 2+F(2,q**(u//2)))
            return c*q**dim(u)
        m=u//2
        s=prod(q**(2*j-1)*(q**(2*j)-1) for j in range(1,m+1))
        if sy:return s
        if u%2:return 2*s
        delta=(1 if h=='+' else -1)*e**i
        return 2*s//(q**m*(q**m+delta))
    def corrected(i):
        u=n-2*k*i
        raw=iso(u,i)
        if local is None:return raw
        idx=1 if u<3 or sy else (2 if q%2==0 else 4)
        z=(gcd(q-1,2) if sy else 1)
        if h in '+-' and q%2:z=2 if (q**(n//2)-(1 if h=='+' else -1))%4==0 else 1
        return F(raw,idx*z)
    if local is None:
        g=F(q**dim(n),8)
        y=corrected(t)*factorial(t)*F(2*k*(q**k+int(e<0)),2*k+1)**t
        block=lambda i:q**(k*i*i)*(1 if e>0 else 2)
        count=maxclasses(n,q)
    else:
        g=order(n,h,q)
        s=part(g,local)
        assert s==part(q**k-e,local)**t*part(factorial(t),local)
        y=corrected(t)*factorial(t)*(2*k*(q**k-e))**t/s
        block=lambda i:prod(q**(j*k)*(q**((i-j)*k)-e**(i-j)) for j in range(i))
        omit=(n,h,q,local) in [(16,'-',3,41),(16,'-',4,257)]
        if omit:assert g%(factorial(local)//2) and g%71
        count=maxclasses(n,q,omit,sy)
    x,dx=min((corrected(i)*block(i)/g,dim(n-2*k*i)+k*i*i-dim(n)) for i in range(1,t+1))
    ans=[]
    for mult,alpha,growth in [(count,F(n-2,2*n),1),(excess(n,h),F(n-2,2*n)-F(1,n if sy else n-2),0)]:
        if local is None and mult:assert dim(a)+k*t+alpha*dx+growth<=0
        assert isinstance(y,(int,F)) and isinstance(x,F)
        ans.append(radical(mult*y,x,alpha) if mult else F(0))
    return tuple(ans)

def partition():
    seen,_=dataset()
    saved=json.loads((D/'coverage.json').read_text())
    tails,local,missing=[],[],set()
    bins=nfail=0
    cut={8:{'S':23},9:{'B':19},10:{'S':32,'+':29,'-':29},11:{'B':32},
         12:{'S':4,'+':5,'-':128},13:{'B':5},14:{'S':5,'+':4,'-':4},
         15:{'B':5},16:{'-':11},20:{'-':4}}
    mat={tuple(row[:5]) for row in read('matrix_cert')}
    for n in range(8,96):
        for h in ('B' if n%2 else 'S' if n==8 else 'S+-'):
            Q=cut.get(n,{}).get(h,2 if n>=48 and n%2==0 else 3)
            ps=list(profiles(n,h))
            d12=(n,h)==(12,'-')
            normal,extra=map(max,zip(*(nonspace(n,h,Q,z) for z in ps if not(d12 and z[0]==3))))
            if d12:
                rem=maxclasses(n,Q,True)
                special=F(3*rem,Q**2)+F(16*10**54*(maxclasses(n,Q)-rem),Q**30)
                normal=max(normal,special)
            line,mov=space_cost(n,h,Q,ps)
            total=normal+extra+line+mov
            assert total<1
            tails.append([n,h,Q,len(ps),*map(ceil6,[normal,extra,line,mov,total])])
            for q in range(2,Q):
                if not pp(q) or (h=='B' and q%2==0):continue
                primes=cross(n,h,q)
                if q==2:
                    bins+=len(pairs(primes))
                    assert all((n,h,q,r,s) in seen for r,s in pairs(primes))
                    continue
                ch={}
                for r in primes:
                    k=int(sp.n_order(q*q,r))
                    z,=[u for u in ps if u[0]==k and (q**k-u[1])%r==0]
                    ch[r]=z
                line,mov=space_cost(n,h,q,set(ch.values()))
                charges={r:nonspace(n,h,q,ch[r],r) for r in primes}
                gap=1-line-mov
                failed={(n,h,q,r,s) for r,s in pairs(primes) if gap<=0 or sum(charges[r])*sum(charges[s])>=gap**2}
                assert failed<=seen
                missing|=failed-(seen-mat)
                nfail+=len(failed)
                top=sum(map(max,zip(*charges.values())))+line+mov
                local.append([n,h,q,len(primes),len(pairs(primes)),len(failed),ceil6(top)])
    assert tails==saved['tails'] and local==saved['local']
    assert missing==mat==set(map(tuple,saved['targets']))
    print('Tails/profiles/worst',len(tails),sum(x[3] for x in tails),max(tails,key=lambda x:x[-1]))
    print('Binary lookups/local models/pairs/failures/grid/matrices',bins,len(local),sum(x[4] for x in local),nfail,nfail-len(mat),len(mat),flush=True)


def flags(n,tw=False):
    # Delete simple roots, then classify each component by its arms.
    nodes=set(range(n))
    edge=[(i,i+1) for i in range(n-2)]+[(2,n-1)]
    def data(left):
        ans,count=1,0
        while left:
            todo=[left.pop()]; deg=[]
            for a in todo:
                nei={i+j-a for i,j in edge if a in (i,j) and i+j-a in left|set(todo)}
                deg.append(len(nei))
                todo+=list(nei&left); left-=nei
            m=len(deg)
            if max(deg)<3:y,b=factorial(m+1),m*(m+1)//2
            elif m==6 and sorted(j for j,x in zip(todo,deg) if x==3) and all(not (x==1 and 2 in (i,j) and v in (i,j)) for i,j in edge for v,x in zip(todo,deg) if v!=n-1):
                y,b=51840,36
            else:y,b=2**(m-1)*factorial(m),m*(m-1)
            ans*=y;count+=b
        return ans,count
    allw,total={6:(51840,36),7:(2903040,63)}[n]
    par=[{0,4},{1,3},{2},{5}] if tw else [{i} for i in nodes]
    rows=[]
    for parabol in par:
        w,b=data(nodes-parabol)
        assert allw%w==0
        rows.append((allw//w,total-b))
    print('Levi diagram deletion',n,tw,sorted(rows))
    return sum(F(w*w,2**k) for w,k in rows)

def endpoints():
    def test(label,val,limit,exact=None):
        assert 0<val<limit and (exact is None or val==exact),(label,val)
        print(label,val,'<',limit)
    def small(label,g,orders,ys,goal):
        assert [u for u in orders if g%u]==([1092] if label=='G2 5' else []) # allowed overcharge
        assert set(ys)==set(goal)
        for p,y in ys.items():
            s=part(g,p)
            idx=[F(g,u) for u in orders if u%s==0]
            assert idx
            test((label,p),sum(F(y*y,i) for i in idx),1,F(*goal[p]))
    for n,q in [(3,19),(5,3),(11,2)]:
        assert (n-1)**2*81<=16*q**(n-1)
        assert q**(n-1)*(q-1)>q*(n*n+1)
        assert (q-1)*q**(n*n)>24*(q+1)**(2*n)*n*(q**n+1)//(q-1)
        if n>=5:assert q**((n-1)*(n-2))>96*n*F(3,2)**(2*n)
    assert 1-3*F(16,81)/(1-F(9,32))>F(1,6)
    q=17
    test('C2',F(32*q+768,q**4)+F((q+1)**4*((9*q*q+6*q+1)*q**3+20000),2*order(4,'S',q)),F(3,4),F(68877227,96884360))
    q=7;u=q*q+q+1
    c=F((q+1)**2,q**5)+F(144,q**7)+F(64,q**6)+F(36,q**8)+F(2*q,q**3-1)+F(4*u*u*q**2*(q**4+1)+36,q**12)
    charges=2*q**14*F(6*(q**3+1),7)**2+9*q**15*(4*q*q+13)+q**10*(4*q**8+10**7)
    test('B3/C3',c+charges/F(9*q**21,20),F(7,10),F(1651732666643,2366860111371))
    q=5
    for h in '+-':
        b=sum(space_cost(8,h,q,list(profiles(8,h)),h=='-'))
        if h=='+':
            b*=3
            geo=8*(9*9*q**12+3*5*q**12+8*2*q**13+9*6*q**12+10*(q**14+q**11))
            other=211*10**10+48*q**9+F(q,2)*(32*q**14+96*q**10+320*q**8)
            extra=F(441,100)*q**8*(geo+other)
            goal=F(3381803234986973,3941802978515625)
        else:
            extra=2*q**26+8*q**24+242*q**20
            goal=F(2899082870914303,3941802978515625)
        test('D4'+h,b+F(20*extra,9*q**28),F(9,10) if h=='+' else F(4,5),goal)
    # Independent order tables specified via primitive factors and subgroup indices.
    G=lambda q:q**6*(q**2-1)**2*(q*q+q+1)*(q*q-q+1)
    for q,Y,extra,goal in [
        (3,{7:6,13:6},[8*168,1092,3*504],{7:(335,1404),13:(151,756)}),
        (4,{3:16,5:12,7:18,13:6},[G(2),1092,604800],{3:(244,325),5:(47,112),7:(79173,83200),13:(807,44800)}),
        (5,{3:16,7:18,31:6},[8*168,G(2),1092,504],{3:(16256,484375),7:(82611,1937500),31:(4,875)})]:
        g=G(q)
        assert set(Y)==set(fac(g))-{2,*fac(q)}
        sl2=q**3-q
        orders=[g//sum(q**j for j in range(6))]*2+[sl2**2]+[2*sl2*q*q*(q**3-i) for i in [-1,1]]*(1+(q==3))
        small('G2 '+str(q),g,orders+extra,Y,goal)
    q=7
    test('G2 tail',F(2*q**13+9*q**12+2*q**11+2*q**10+q**7+sum([8*168,504,1092,G(2),175560])*q**4,G(q)),F(1,2),F(9618839,19764864))
    d=2**12*3**4*49*13
    # Local ratios computed from total numbers of Sylows, not normalizer quotients in code.
    g=2**11*27*25*13
    sizes=[11232]*2+[10240,7800,6144,1440,1440,1200]
    for p,nums,goal in [(3,[52,52],F(1,800)),(5,[26,1],F(35,4992)),(13,[144,144,300],F(33,6400))]:
        sub=[m for m in sizes if m%part(g,p)==0]
        assert len(sub)==len(nums) and all(k%p==1 and m%(k*part(g,p))==0 for m,k in zip(sub,nums))
        low=g//max(m//k for m,k in zip(sub,nums))
        test(('Tits',p),sum(g//m*F(k,low)**2 for m,k in zip(sub,nums)),1,goal)
    q=8
    test('Ree tail',F(121*(2*q**16+q**15+8*q**10+8*q**8+1000*q*q+3*2184),q**17*(q-1)*(q**4-1)),F(1,100),F(1005212625245763,896497800823439360))
    g=2**24*3*63*255*4095
    small('F4 2',g,[32768*1451520,2**20*1008,47377612800,6*order(8,'+',2),3*d]*2+[2*168**2,2*216**2,35942400,4*6065280],
        {3:128,5:96,7:72,13:12,17:8},{3:(1333,127400),5:(35041,129948),7:(4493,2263040),13:(7391,127948800),17:(1,546)})
    q=3
    test('F4 tail',F(54*(2*q**5+2*q**4+q+100),q**12),1,F(1502,19683))
    flag=max(flags(6),flags(6,True))
    u=5*F(3*8192+8*128+2040,2**39)
    test('E6 regular',flag+u*(27*64)**2,F(4,5),F(13071051,16777216))
    test('E6 d5',flag*9+u*(3*256)**2,F(4,5),F(848223,2097152))
    test('E7',flags(7)*3**6+18**2*(F(48*504,2**28)+F(2000000,2**37)),F(1,10),F(461657633841,8796093022208))
    test('E8',40000*(F(52,2**29)+F(360*8*61,7*2**34)),F(1,10),F(1829375,29360128))




def roots():
    X=sp.Symbol('t')
    deg={6:[2,5,6,8,9,12],7:[2,6,8,10,12,14,18],8:[2,8,12,14,18,20,24,30]}
    # Reflection words are input certificates. Everything else is recomputed.
    E={6:{2:'024135'*6,5:'01245'*2,8:'01235',9:'40442501451530121000452531002351054305145103204434'},
       7:{4:'012346'*3,5:'012456'*3,7:'012345',8:'012356',10:'123456',12:'012346',14:'0123456'*9+'012345'},
       8:{7:'0234567'*2,9:'0123457'*2,14:'25470036206043104352275321034451360710452100523251',
          18:'0123457',20:'13272671740302210512447226564456420201025004070065'}}
    T={1:('',12),2:('010210',12),3:('01021310',24),6:('0103',24),12:('01',4)}
    FF={1:('',1152),2:('010210212321021232102123',1152),3:('0102102321021232',72),4:('010210232123',96),
        6:('01021232',72),8:('012123',8),12:('0123',12)}
    # Reciprocal polynomials for Ree. The leading coefficient is one.
    RR=[(X**2-2,'',16),(X**2+2,'010210213210',48),(X**2-2*X+2,'010210',96),
        (X**2+2*X+2,'010210213210213210',96),(X**4-2*X**2+4,'0121',6),
        (X**4-2*X**3+2*X**2-4*X+4,'01',12),(X**4+2*X**3+2*X**2+4*X+4,'0102103210',12)]
    @cache
    def possible(b,coef):
        poly=sp.Poly.from_list(list(coef),X,domain=sp.ZZ)
        det=abs(int(sp.resultant(b,poly,X)))
        assert det!=0
        return set(fac(det))
    def test(b,W,h,exclude):
        # Multiply by t^(h-1), where t is the inverse of the field parameter.
        # Compute the vector polynomial by Horner reduction. If one coordinate
        # is nonzero, all bad primes divide its integer norm. Test these primes
        # by polynomial gcd over the residue field (no rational Bezout steps).
        k=b.degree()
        V=np.zeros((k,len(R),n),dtype=np.int64)
        coeff=np.array([int(z) for z in b.all_coeffs()[1:]])[:,None,None]
        M=R@C if n>4 else R
        if n==4:W=W.T
        for _ in range(h):
            V=np.concatenate([V[1:],np.zeros_like(V[:1])])-coeff*V[0]
            V[-1]+=M
            M=M@W
        null=[]
        for row,r in zip(V.transpose(1,2,0),R):
            ff=[tuple(map(int,p)) for p in row if p.any()]
            if not ff:null.append(r);continue
            bad=possible(b,min(ff,key=lambda c:sum(map(abs,c))))
            for p in bad:
                if exclude(p):continue
                g=sp.Poly(b.as_expr(),X,modulus=p)
                for s in ff:g=g.gcd(sp.Poly.from_list(s,X,modulus=p))
                assert g.degree()==0,(n,W,r,p)
        return null
    def stabilizer(W,d,Z):
        # Integral Gram matrix on the quotient by the root subsystem.
        # Orthogonal projection using the Schur complement, no projection
        # coordinates or 3-D boolean candidate matrix.
        H=R@C@R.T
        if Z:
            ix=[loc[tuple(Z[j])] for j in sp.Matrix(np.array(Z).T).rref()[1]]
            B=sp.Matrix(H[np.ix_(ix,ix)])
            H=H*int(B.det())-H[:,ix]@np.asarray(B.adjugate(),dtype=np.int64)@H[ix,:]
        pos={}
        rep=[]
        for j,row in enumerate(H):
            if row.tobytes() not in pos:pos[row.tobytes()]=j;rep.append(j)
        perm=[loc[tuple(v)] for v in R@W.T]
        powers=[rep]
        for _ in range(d):powers.append([perm[j] for j in powers[-1]])
        assert np.array_equal(H[powers[-1]],H[rep])
        def partition_by(sign):
            groups=defaultdict(list)
            for u in rep:groups[sign(u)].append(u)
            return groups.values()
        rot={u:tuple(p[j] for p in powers[:-1]) for j,u in enumerate(rep)}
        sig={u:tuple(H[list(rot[u]),u]) for u in rep}
        bound=1
        while True:
            candidates=[v for v in partition_by(sig.get) if len(v)>1]
            if not candidates:break
            options=min(candidates,key=lambda a:len(a))
            bound*=len(options)
            v=options[0]
            sig={u:(sig[u],tuple(H[list(rot[v]),u])) for u in rep}
        return bound
    def word(s,gens=None):
        if gens is None:gens=S
        a=I
        for i in s:a=a@gens[int(i)]
        return a
    def special(gens,w=None):
        u,v=[word(z,gens) for z in ('01','21021232102123')]
        if w is None:u,v=u.T,v.T
        assert np.array_equal(u@v,v@u)
        blocks=[] if w is None else [w+I]
        def nullity(mods):
            a=np.vstack(mods).copy()%3
            # Modular row reduction over F3
            i=0
            for j in range(n):
                opts=np.flatnonzero(a[i:,j])
                if len(opts)==0:continue
                t=i+opts[0];a[[i,t]]=a[[t,i]]
                a[i]=(a[i]*a[i,j])%3
                a[i+1:]=(a[i+1:]-a[i+1:,j,None]*a[i])%3
                i+=1
            return n-i
        assert np.array_equal(u@u@u,I) and np.array_equal(v@v@v,I)
        assert nullity(blocks+[u-I,v-I])==1
        for i,j in it.product(range(3),repeat=2):
            if i+j:
                z=np.linalg.matrix_power(u,i)@np.linalg.matrix_power(v,j)
                if w is not None:assert np.array_equal(w@z,z@w)
                assert nullity(blocks+[z-I])==2
    count=0;worst={};exception=set()
    for typ in ('D','F',6,7,8):
        n=4 if isinstance(typ,str) else typ
        I=np.eye(n,dtype=np.int64)
        C=2*I
        for i in range(1,n):
            j=i-1 if i<n-1 or typ=='F' else (1 if typ=='D' else 2)
            C[i,j]=C[j,i]=-1
        if typ=='F':C[2,1]=-2
        S=np.array([I-np.outer(I[:,i],C[i]) for i in range(n)])
        # Only positive roots, obtained by raising height one reflection at a time.
        pool={tuple(r) for r in I}; queue=list(pool)
        for r in queue:
            for i,v in enumerate(C@r):
                if v<0:
                    b=tuple(np.asarray(r)-v*I[i])
                    if b not in pool:pool.add(b);queue.append(b)
        R=np.array(sorted(pool|{tuple(-np.array(z)) for z in pool}))
        loc={tuple(r):i for i,r in enumerate(R)}
        assert len(R)=={'D':24,'F':48,6:72,7:126,8:240}[typ]
        assert all(tuple(v) in loc for g in S for v in R@g.T)
        if n==4:
            W=[I];seen={I.tobytes()}
            for a in W:
                for b in S@a:
                    if b.tobytes() not in seen:W.append(b);seen.add(b.tobytes())
            assert len(W)==(192 if typ=='D' else 1152)
            W=np.array(W)
            if typ=='F':special(S)
            cases=[(sp.cyclotomic_poly(d,X),s,c,d) for d,(s,c) in (T if typ=='D' else FF).items()]
            if typ=='F':cases.extend([(*r,0) for r in RR])
            for poly,s,c,d in cases:
                tau=I[:,[2,1,3,0]] if typ=='D' else (I if d else I[:,::-1]@np.diag([2,2,1,1]))
                a=word(s)@tau
                assert np.count_nonzero(np.all(a@W==W@a,axis=(1,2)))==c,(s,c)
                b=sp.Poly(poly,X)
                ch=sp.Matrix(a).charpoly(X).as_expr()
                expect=(X-(-1)**(d+1))*(X**3-(-1)**(d+1)) if typ=='D' and d<=2 else poly**(4//b.degree())
                assert sp.expand(ch-expect)==0
                h=next(j for j in range(1,49) if (d or j%2==0) and np.array_equal(np.linalg.matrix_power(a,j),I*(1 if d else 2**(j//2))))
                assert not test(b,a,h,lambda r:r<=3)
                count+=1
            print('Root/centralizer rows',typ,len(cases))
            continue
        for d in sorted({j for k in deg[n] for j in sp.divisors(k)}):
            div=[k//d for k in deg[n] if k%d==0];a=len(div)
            s=E[n].get(d)
            if s is None:
                h=max(deg[n])
                s=''.join(map(str,range(n)))*(h//d) if h%d==0 else '30101440433034162363717167612744567634435670576760'*(24//d)
            w=word(s)
            assert np.array_equal(np.linalg.matrix_power(w,d),I)
            if n==6 and d==2:
                assert np.array_equal(w,-I[:,[4,3,2,1,0,5]])
                special([S[0]@S[4],S[1]@S[3],S[2],S[5]],w)
            if n==8 and d==4:assert np.array_equal(w@w,-I)
            b=sp.Poly(sp.cyclotomic_poly(d,X),X)
            ch=sp.Poly(sp.Matrix(w).charpoly(X).as_expr(),X)
            rem=ch.exquo(b**a)
            assert rem.rem(b)!=0
            zero=test(b,w,d,lambda p:p==2 or (p-1)%d!=0)
            l=sp.Matrix(np.array(zero)).rank() if zero else 0
            h=len(zero)
            assert (l,h)=={(6,5):(1,2),(7,4):(3,6),(7,8):(3,6),(7,12):(3,6),
                (7,5):(2,6),(7,10):(2,6),(8,7):(1,2),(8,14):(1,2),(8,9):(2,6),(8,18):(2,6)}.get((n,d),(0,0))
            if d==1 or d==2 and n>6:
                assert np.array_equal(w,(-1)**(d+1)*I)
                c=prod(deg[n])
            else:c=stabilizer(w,d,zero)
            if (n,d)==(6,2):assert rem.as_expr()==(X-1)**2 or sp.expand(rem.as_expr()-(X-1)**2)==0
            k={6:8 if h else 6,7:13,8:14}[n]
            assert k>=n+h and n-l>=a*b.degree()
            corr=F(sum(abs(int(z))*2**j for j,z in enumerate(reversed(b.all_coeffs()))),2**b.degree())
            # Independent prime sweep. All Weyl contributions divide degrees <=30.
            rr=[int(p) for p in sp.primerange(3,500) if (p-1)%d==0]
            assert rr[-1]>30
            for p in rr:
                u=prod(part(t,p) for t in div)
                if u>1:exception.add((n,d,p))
                r=F(c*(1+(l==2)),p**a*u*2**(k-n-h))
                r*=F(9,4) if (n,d)==(6,2) else corr**a*F(3,2)**(n-l-a*b.degree())
                worst[n,k]=max(worst.get((n,k),0),r)
            print('E',n,d,'mult',a,'roots',h,'rank',l,'bound',c)
            count+=1
    assert exception=={(6,1,3),(6,1,5),(6,2,3),(8,4,5)}|set(it.product((7,8),(1,2),(3,5,7)))
    assert worst=={(6,6):27,(6,8):F(465,176),(7,13):6,(8,14):175},worst
    assert count==58
    print('All 58 torus checks. Maximum E constants',worst,flush=True)

if __name__=='__main__':
    tasks={'endpoints':endpoints,'roots':roots,'partition':partition,'matrix':matrix,'binary':binary}
    for t in sys.argv[1:] or tasks:
        print('Running',t,flush=True)
        tasks[t]()
    print('All requested arithmetic and certificate checks passed.',flush=True)
