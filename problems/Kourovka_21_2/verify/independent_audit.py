"""Independent arithmetic audit of Kourovka 21.2. Python 3.12, SymPy.
Run from audit2 with python -B independent_audit.py. No candidate imports.
The replay outputs are consulted for comparison, never as rejection oracles.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, count
from math import factorial as fact, prod, gcd, lcm, isqrt
from fractions import Fraction as Q
from pathlib import Path
import hashlib, json, re, tarfile
from sympy import factorint
if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parent
R = ROOT / 'replay'
CAP = 10**60
report = {}
def read(name):
    return json.loads((R/(name+'.json')).read_text(encoding='utf8'))
def record(label, result):
    report[label] = result
    print(label, str(result)[:520], flush=True)
def sieve(hi):
    yes = bytearray([1])*(hi+1)
    for i in range(2,hi+1):
        if yes[i]:
            yield i
            for j in range(i*i,hi+1,i):
                yes[j]=0
PR = tuple(sieve(70000))
def powers(hi):
    assert hi<=70000
    for p in PR:
        if p>hi: return
        q=p
        for f in count(1):
            if q>hi: break
            yield q,p,f
            q*=p
big = set()
@cache
def prove_prime(p):
    if p<100000:
        assert p>=2 and all(p%k for k in range(2,isqrt(p)+1))
        return
    # Separate witnesses for the different prime divisors, by Pocklington.
    # Full p-1 factored. Each prime divisor of p must be 1 mod p-1.
    for r in factor(p-1):
        for a in count(2):
            assert a<p and pow(a,p-1,p)==1
            if gcd(p,pow(a,(p-1)//r,p)-1)==1: break
    if p>2**64: big.add(p)
@cache
def factor(m):
    assert m>0
    d={int(k):int(v) for k,v in factorint(m).items()}
    assert prod(r**a for r,a in d.items())==m
    for r,a in d.items():
        assert a>0
        prove_prime(r)
    return d
@cache
def divs(m):
    ans=[1]
    for p,a in factor(m).items(): ans=[x*p**i for x in ans for i in range(a+1)]
    return tuple(sorted(ans))
@cache
def phi(m):
    y=m
    for p in factor(m): y-=y//p
    return y
def vp(m,p):
    a=0
    assert m
    while m%p==0: a+=1; m//=p
    return a
@cache
def cy(d,q):
    # Evaluate by the squarefree Mobius sum, including signed q.
    u=v=1
    for mask in range(2**len(factor(d))):
        j=d
        for i,p in enumerate(factor(d)):
            if mask>>i&1: j//=p
        if mask.bit_count()%2: v*=q**j-1
        else: u*=q**j-1
    assert u%v==0
    return u//v
def prim(e,q):
    # Largest-prime formulation, independent of gcd(e,Phi_e).
    assert e>2
    z=cy(e,q)
    p=max(factor(e))
    if z%p==0:
        assert z%(p*p)!=0
        z//=p
    assert z* gcd(e,cy(e,q)) == cy(e,q)
    return z
def mult_order(q,r,limit):
    a=1
    for i in range(1,limit+1):
        a=a*q%r
        if a==1: return i
    raise AssertionError((q,r,limit))
def signed_length(i):
    return i if not i%4 else 2*i if i%2 else i//2
# Use cyclotomic multiplicities, including exceptional types recorded directly.
# (nu, multiplicity of Phi_1, Phi_2, ... supplied sparsely).
EX={
'Sz':(2,{1:1,4:1}), 'R':(3,{1:1,2:1,6:1}),
'G2':(6,{1:2,2:2,3:1,6:1}), '3D4':(12,{1:2,2:2,3:2,6:2,12:1}),
'2F4':(12,{1:2,2:2,4:2,6:1,12:1}),
'F4':(24,{1:4,2:4,3:2,4:2,6:2,8:1,12:1}),
'E6':(36,{1:6,2:4,3:3,4:2,5:1,6:2,8:1,9:1,12:1}),
'2E6':(36,{1:4,2:6,3:2,4:2,6:3,8:1,10:1,12:1,18:1}),
'E7':(63,{1:7,2:7,3:3,4:2,5:1,6:3,7:1,8:1,9:1,10:1,12:1,14:1,18:1}),
'E8':(120,{1:8,2:8,3:4,4:4,5:2,6:4,7:1,8:2,9:1,10:2,12:2,14:1,15:1,18:1,20:1,24:1,30:1})}
def parts(s):
    m=re.fullmatch(r'(L|U|S|D\+|D-)(\d+)',s)
    assert m,s
    a,b=m.groups()
    return a,int(b)//(2 if a=='S' else 1)
def name(k,n):return k+str(2*n if k=='S' else n)
@cache
def spec(s):
    if s in EX: return EX[s]
    k,n=parts(s)
    if k in ('L','U'):
        a=n*(n-1)//2
        idx={i if k=='L' else signed_length(i):n//i-int(i==1) for i in range(1,n+1)}
    else:
        a=n*n if k=='S' else n*(n-1)
        top=n if k=='S' else n-1
        idx={i:top//(i//gcd(i,2)) for i in range(1,2*n+1)}
        if k!='S':
            for i in divs(n if k=='D+' else 2*n):
                if k=='D+' or n%i: idx[i]+=1
    return a,{i:v for i,v in idx.items() if v}
def nu(s):return spec(s)[0]
def idx(s):return spec(s)[1]
def top(s):return max(idx(s))
def center(s,q):
    if s in EX:
        if s=='E7': return gcd(q-1,2)
        if s in ('E6','2E6'):return gcd(q-(1 if s=='E6' else -1),3)
        return 1
    k,n=parts(s)
    if k in ('L','U'): return gcd(n,q-1 if k=='L' else q+1)
    if k=='S':return gcd(2,q-1)
    return gcd(4,pow(q,n,4)+(-1 if k=='D+' else 1))
@cache
def size(s,q):
    a,I=spec(s)
    m=q**a * prod(cy(i,q)**v for i,v in I.items())
    z=center(s,q)
    assert m%z==0
    return m//z
@cache
def split_order(s,p,f):
    q=p**f
    z=center(s,q)
    c=Counter({p:nu(s)*f})
    for i,e in idx(s).items():
        for r,j in factor(cy(i,q)).items(): c[r]+=e*j
    c.subtract(factor(z))
    assert min(c.values())>=0 and prod(r**e for r,e in c.items())==size(s,q)
    return dict(+c)
def outer(s,p,f):
    z=center(s,p**f)
    if s in EX:
        return f*z*(3 if s=='3D4' else 2 if (s in ('E6','2E6') or
            s=='G2' and p==3 or s=='F4' and p==2) else 1)
    k,n=parts(s)
    return f*z*(6 if s=='D+4' else 1 if s=='L2' or (k=='S' and
                  not (n==2 and p==2)) else 2)
def ok(s,p,f):
    if s in ('Sz','2F4','R'):return p==(3 if s=='R' else 2) and f>=3 and f%2==1
    return p**f >= {'L2':4,'U3':3,'S4':3,'G2':3}.get(s,2)
def rows(maxratio=Q(159,2)):
    # These ratios are nondecreasing. Stop immediately above the cutoff.
    for k,first in [('L',2),('U',3),('S',2),('D+',4),('D-',4)]:
        for n in count(first):
            s=name(k,n)
            if nu(s)>maxratio*top(s): break
            yield s
    yield from (s for s in EX if nu(s)<=maxratio*top(s))
ALL=tuple(rows())
assert len(ALL)==(159+317+158+156+157+10)
assert all(4*nu(s)%top(s)==0 for s in ALL)
SP=dict(zip("M11 M12 M22 M23 M24 J1 J2 J3 J4 HS McL Suz Co1 Co2 Co3 He Ru ON HN Ly Th Fi22 Fi23 F3+ B M 2F4(2)'".split(),
(7920,95040,443520,10200960,244823040,175560,604800,50232960,
 86775571046077562880,44352000,898128000,448345497600,4157776806543360000,
 42305421312000,495766656000,4030387200,145926144000,460815505920,273030912000000,
 51765179004000000,90745943887872000,64561751654400,4089470473293004800,
 1255205709190661721292800,4154781481226426191177580544000000,
 808017424794512875886459904961710757005754368000000000,17971200),strict=True))
assert size('2F4',2)==2*SP["2F4(2)'"]
def labels(s,q):
    if s=='L2' and q in (4,5,7,9) or s=='S4' and q==3 or s=='L4' and q==2:return ()
    if s.startswith('D'): return ('O%d%s(%d)'%(2*parts(s)[1],s[1],q),)
    base=s+'('+str(q)+')'
    if s.startswith('S') and s!='Sz' and parts(s)[1]>=3 and q%2:
        return base,'O%d(%d)'%(2*parts(s)[1]+1,q)
    return (base,)
# Enumeration by admissible defining primes and nu. No candidate imports.
def possibilities(N,F,alternating=True):
    for g,m in SP.items():
        if N%m==0:yield g,m,2
    if alternating:
        for i in count(5):
            m=fact(i)//2
            if m>N or N%m:break
            yield 'A'+str(i),m,4 if i==6 else 2
    for p,v in F.items():
        for s in below(v):
            for f in range(1,v//nu(s)+1):
                if not ok(s,p,f): continue
                q=p**f
                m=size(s,q)
                if N%m==0:
                    for g in labels(s,q):yield g,m,outer(s,p,f)
@cache
def below(v):
    assert v<=1000
    return [s for s in ALL if nu(s)<=v]

def list_field(t,i):
    while t[i] in ' \t\r\n,': i+=1
    if t[i]!='[':raise ValueError
    j=i; depth=0; quote=False
    while j<len(t):
        c=t[j]; j+=1
        if quote:
            if c=='\\':j+=1
            elif c=='"':quote=False
        elif c=='"':quote=True
        elif c=='[': depth+=1
        elif c==']':
            depth-=1
            if depth==0: return t[i:j],j
    raise ValueError
def independent_table(t,i):
    # Separate top-level lists. Use stable images (intersection of all
    # iterated images) to get the p-regular classes, then their preimages.
    _,i=list_field(t,i)
    v,i=list_field(t,i)
    S=json.loads(v)
    maps,i=list_field(t,i)
    n=S[0]
    maps=re.sub(r'\s','',maps)
    if not re.fullmatch(r'\[(?:(?:\[\d+(?:,\d+)*\])?,)*(?:\[\d+(?:,\d+)*\])?\]',maps):
        raise ValueError
    chunks=maps[1:-1].replace('],[',']|[')
    chunks=re.sub(r'\],',']|',chunks)
    chunks=re.sub(r',\[','|[',chunks)
    chunks=re.sub(r',+',lambda x:'|'*len(x[0]),re.sub(r'\[[\d,]+\]',lambda x:x[0].replace(',',':'),chunks))
    A={j:json.loads(b.replace(':',',')) for j,b in enumerate(chunks.split('|'),1) if b}
    if set(A)!=set(factor(n)): raise ValueError
    full=set(range(1,len(S)+1))
    orders=[1]*(len(S)+1)
    for p,items in A.items():
        if len(items)!=len(S) or not set(items)<=full:raise ValueError
        perm=dict(zip(sorted(full),items))
        U=full
        while (V:={perm[j] for j in U})!=U:U=V
        while U!=full:
            for j in full-U:orders[j]*=p
            L={j for j in full if perm[j] in U}
            assert U<L
            U=L
    c=Counter()
    for j,x in enumerate(S,1):
        assert n%x==0 and x%orders[j]==0
        c[orders[j]]+=n//x
    assert sum(c.values())==n and c[1]==1
    return dict(c)
def build_db():
    path=ROOT/'sources'/'ct.tar.gz'
    if not path.is_file():path=R/'ctbllib.tar.gz'
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434'
    compare=read('tables')
    db={}
    with tarfile.open(path) as archive:
        for entry in archive:
            if entry.name.endswith('attr_asinfo.json'):
                ids={k for k,(v,h) in json.load(archive.extractfile(entry))['automatic'] if k==v and h==[1,1]}
                assert ids==set(compare['simple'])
            if '/data/cto' not in entry.name or not entry.name.endswith('.tbl'):continue
            t=archive.extractfile(entry).read().decode('latin1').replace('\\\n','')
            for m in re.finditer(r'(?m)^MOT\(\s*"([^"]+)"',t):
                g=m[1]
                if g not in compare['profiles']: continue
                assert g not in db
                c=independent_table(t,m.end())
                assert c=={int(k):v for k,v in compare['profiles'][g].items()},g
                assert all(v%phi(k)==0 for k,v in c.items())
                assert all(k in c for k in factor(sum(c.values())))
                db[g]=c
    assert db.keys()==compare['profiles'].keys()
    assert all(sum(db[g].values())==m for g,m in SP.items())
    direct=ids & db.keys()
    record('GAP',dict(profiles=len(db),simple=len(direct),order_checks=len(SP)))
    return db,direct
def alt_profile(n,odd=False):
    # Conjugacy classes of S_n by cycle-type multiplicities.
    c=Counter()
    def visit(left,k,order,sign,z):
        if not left:
            if odd or sign==1: c[order]+=fact(n)//z
            return
        if k>left:return
        for a in range(1,left//k+1):
            visit(left-k*a,k+1,lcm(k,order),sign*(-1)**(a*(k-1)),z*k**a*fact(a))
        visit(left,k+1,order,sign,z)
    visit(n,1,1,1,1)
    assert sum(c.values())==fact(n)//(1 if odd else 2)
    return dict(c)
def psl(q):
    p,=factor(q)
    c={1:1,p:q*q-1}
    for m in (q-1,q+1):
        z=m//gcd(2,m)
        for d in divs(z)[1:]:c[d]=phi(d)*(q*(2*q-m)//2)
    N=size('L2',q)
    assert sum(c.values())==N
    return c
def add_profiles(db,direct,a=28,b=32):
    d=db.copy(); targets=set(direct)
    for i in range(5,a+1):
        g='A'+str(i); c=alt_profile(i)
        assert d.get(g,c)==c
        d[g]=c;targets.add(g)
        d['Sym'+str(i)]=alt_profile(i,True)
    for q,p,f in powers(b):
        if q<4:continue
        g={4:'A5',5:'A5',7:'L3(2)',9:'A6'}.get(q,'L2(%s)'%q)
        c=psl(q)
        assert d.get(g,c)==c
        d[g]=c;targets.add(g)
    return d,targets
def mass(c,r):return sum(x for j,x in c.items() if j%r==0)
def force(F,adj):
    # Test the modular orders directly by their cycles. Union the (3) pairs.
    subsets=[]
    for a,b in combinations(F,2):
        if a*b in adj:continue
        def free(r,s):
            z=s**F[s]
            return any(pow(r,k,z)==1 for k in range(1,F[r]+1))
        if free(a,b) or free(b,a): continue
        group={a,b}
        for old in subsets[:]:
            if old&group: group.update(old);subsets.remove(old)
        subsets.append(group)
    return max(subsets,key=prod,default=set())
def aut_test(F,c,g):
    r={'L3(2)':7,'U4(2)':5,'L3(5)':31,'U5(2)':11}[g]
    N=sum(c.values())
    assert F[r]==1
    good=[]
    for e in divs(gcd(r-1,N)):
        if N*(r-1)>mass(c,r)*r*e:continue
        good.append(e)
        assert any(mass(c,p)<N-N//(p**a) for p,a in factor(e).items())
    report.setdefault('cyclic',{})[g]=[r,mass(c,r),good]
    return {r}
@cache
def lin(p,a):return prod(p**a-p**k for k in range(a))
def test_target(g,N,F,adj,db,exact=False,only_prime=False):
    required=force(F,adj)
    if not required and exact:required=aut_test(F,adj,g)
    assert required,g
    stats=Counter()
    proof=[]
    for label,t,o in possibilities(N,F):
        if t==N:continue
        stats['divisors']+=1
        if t%prod(required):
            stats['forced_primes']+=1;continue
        c=db.get(label)
        if exact and label.startswith('L2(') and c is None:c=psl(int(label[3:-1]))
        if c:assert sum(c.values())==t
        if c and not only_prime and (not c.keys()<=adj.keys() if exact else
            any(r*s in c and r*s not in adj for r,s in combinations(F,2))):
            stats['spectrum']+=1;continue
        for j in divs(gcd(N//t,o)):
            stats['indices']+=1
            K=N//t//j
            if exact and j>1 and all(mass(adj,r)<N-N//r for r in factor(j)):
                stats['cyclic']+=1;proof.append([label,j,'cyclic']);continue
            options=c if exact and c else [r for r in F if t%r==0]
            for p in F:
                if K%p:continue
                a=vp(K,p)
                if lin(p,a)%t==0:continue
                bad=next((d for d in options if d%p and p*d not in adj),None)
                if bad:
                    stats['action']+=1
                    proof.append([label,j,p,a,bad])
                    break
            else:raise AssertionError((g,label,N,t,j,K,required))
    return stats,sorted(required),proof
def exact_sieve(db,targets):
    audit=read('sieve')
    need={g for g in targets if not g.startswith('L2(')}
    assert need==set(audit) and set(SP)<=need and {'A'+str(i) for i in range(5,29)}<=need
    total=Counter(); evidence={}
    for g in sorted(need):
        c=db[g];N=sum(c.values());F=factor(N)
        assert any(a==g and b==N for a,b,_ in possibilities(N,F)),g
        v,u,w=test_target(g,N,F,c,db,True)
        assert audit[g]['forced']==u and v==audit[g]['stats'] and not audit[g]['left'],g
        evidence[g]={'forced':u,'reject':w}
        total.update(v)
    record('exact_sieve',dict(targets=len(need),**total))
    report['sieve_certificates']=evidence
    return need

I={'L3':(3,),'U3':(6,),'S4':(4,),'Sz':(4,),'R':(6,),'G2':(3,6),
   '3D4':(12,),'2F4':(12,),'F4':(8,12),'E6':(8,9,12),'2E6':(8,12,18),
   'E7':(7,9,14,18),'E8':(15,20,24,30)}
def cutoff(s):return 64 if s in ('E7','E8') else 2048 if s in ('E6','2E6') else 1024
def component(s,q):
    e={'G2':(3 if q%3==2 else 6),'E6':9,'2E6':18,'E8':15}.get(s,I[s][-1])
    return prim(e,q)*(prim(24,q)*prim(30,q) if s=='E8' else 1)
def finite_low(db,verified):
    counts=Counter();total=0;comparisons=0; ex=0
    for s in I:
        assert lcm(*I[s])>=nu(s)
        for q,p,f in powers(cutoff(s)-1):
            if not ok(s,p,f):continue
            g=s+'('+str(q)+')' if (s,q)!=('S4',3) else 'U4(2)'
            N=size(s,q)
            if g in verified:
                assert sum(db[g].values())==N;continue
            F=split_order(s,p,f);counts[s]+=1
            if s!='E7':
                M=component(s,q)
                assert M>1 and M%2 and N%M==0 and gcd(N//M,M)==1
            B={i:prim(i,q) for i in I[s]}
            for r,a in F.items():
                if a<2:continue
                if s=='E7':
                    bars=[v for i,v in B.items() if v%r and
                          (q+(-1 if i<10 else 1))//gcd(2,q-1)%r]
                    assert len(bars)>=2
                    b=prod(bars)
                else:
                    b=M if M%r else N//M
                    if r==p:b=lcm(b,*B.values())
                assert b>1 and gcd(b,r)==1
                total+=a-1
                val=1
                for j in range(1,a):
                    val=val*r%b
                    assert val!=1,(s,q,r,j)
            for g1,t,o in possibilities(N,F):
                if t<N:
                    comparisons+=1
                    assert o%(N//t),(g,g1,N//t)
    for m in SP.values():
        for p,a in factor(2*m).items():
            for s in I:
                for f in range(1,a//nu(s)+1):
                    if p**f>=cutoff(s) and ok(s,p,f):
                        ex+=1
                        assert size(s,p**f) not in (m,2*m)
    assert counts==read('families')['small'] and ex==41
    record('finite_low',dict(cases=sum(counts.values()),by_type=dict(counts),
       abelian_exponents=total,proper_orders=comparisons,sporadic=ex))
def through12(db,verified):
    B=10**12
    entries={g:t for g,t in SP.items() if t<=B}
    entries.update({'A'+str(i):fact(i)//2 for i in range(5,18) if fact(i)//2<=B})
    for q,p,f in powers(15000):
        for s in below(40):
            if q**nu(s)>B or not ok(s,p,f):continue
            m=size(s,q)
            if m<=B:
                for g in labels(s,q):
                    assert g not in entries
                    entries[g]=m
    extras={};binning=Counter()
    for g,N in entries.items():
        if g.startswith('L2('):binning['L2']+=1;continue
        if g in verified:
            assert sum(db[g].values())==N
            binning['previous']+=1;continue
        s,q=g[:-1].split('(');M=component(s,int(q))
        assert gcd(M,N//M)==1 and not N%M
        F=factor(N)
        E={p*r for p,r in combinations(F,2) if (M%p==0)==(M%r==0)}
        stats,u,w=test_target(g,N,F,E,db,only_prime=True)
        extras[g]=(M,u,w)
        binning['extra']+=1
    check=read('bounded')
    assert check['total']==len(entries) and set(check['additional'])==set(extras)
    assert all(check['additional'][g]['R']==v[0] for g,v in extras.items())
    record('through12',dict(binning,targets=len(entries),actions=[g for g,v in extras.items() if v[2]]))
    report['extra_certificates']=extras
def torus_edges(s,q,p,F):
    # Dynamic programming on arbitrary compositions. Keep all attainable order
    # products in each dimension with the parity of the number of plus factors.
    k,n=parts(s)
    lin=k in ('L','U')
    dp=[{(1,0)}]
    for a in range(1,n+1):
        t=set()
        for b in range(1,a+1):
            plus=[int(k=='U' and b%2)] if lin else [0,1]
            for j in plus:
                m=q**b+2*j-1
                t.update((c*m,h^j) for c,h in dp[a-b])
        dp.append(t)
    denom=center(s,q)*(q+(1 if k=='U' else -1) if lin else 1)
    E=set()
    for m,b in dp[n]:
        if k.startswith('D') and b!=(k=='D-'): continue
        assert m%denom==0
        T=m//denom
        E.update(r*t for r,t in combinations([x for x in F if T%x==0],2))
    for r in F:
        if p==r:continue
        i=mult_order(q,r,2*n)
        l=(signed_length(i) if k=='U' else i) if lin else i//gcd(i,2)
        if r==2 or l<=n-(1 if k=='S' else 2): E.add(p*r)
    return E
def through60(db,verified):
    trace=read('classical'); assert trace['limit']==CAP
    remaining={}; labels_seen=set();old=set();stats=Counter();proof={}
    topq=max(i for i in range(1,20000) if i**15<=16*CAP)
    assert (topq+1)**15>16*CAP
    for q,p,f in powers(topq):
        for k,n0 in [('L',4),('U',4),('S',3),('D+',4),('D-',4)]:
            for n in count(n0):
                s=name(k,n)
                if q**nu(s)>CAP:break
                N=size(s,q)
                if N>CAP:continue
                F=split_order(s,p,f)
                E=torus_edges(s,q,p,F)
                for g in labels(s,q) or ('L4(2)',):
                    assert g not in labels_seen
                    labels_seen.add(g)
                    if g in db:
                        assert sum(db[g].values())==N and all(r*t in E for r,t in combinations(F,2) if r*t in db[g])
                    if g in verified or g=='L4(2)':
                        old.add(g);continue
                    v,u,w=test_target(g,N,F,E,db)
                    if w:proof[g]=w
                    stats.update(v)
                    remaining[g]=u
    assert trace['targets'].keys()==remaining.keys()
    for g,u in remaining.items():
        v=trace['targets'][g]
        assert u==v['forced'] and not v['left']
    record('through60',dict(max_q=topq,names=len(labels_seen),previous=len(old),pairs=len(remaining),rejects=dict(stats)))
    report['classical_actions']=proof
def alternating():
    W=fact(999)//2
    factors={p:vp(W,p) for p in PR if p<=999}
    assert prod(p**a for p,a in factors.items())==W
    opts=list(possibilities(W,factors,False))
    for n in range(13,1000):
        L=[p for p in PR if n<2*p<=2*n]
        assert len(L)>=2
        m=fact(n)//2
        u=prod(L)
        assert all(t%u or m%t for g,t,o in opts)
        if 29<=n<=63:assert fact(n//2+1)//2>n**(n.bit_length()-1) or fact(max(L))//2>n**(n.bit_length()-1)
    small=[p for p in PR if 3<=p<=79]
    for omit in small+[0]:
        sums={0}
        for p in small:
            if p!=omit:sums |= {x+p for x in sums}
        assert set(range(28,351))<=sums
    weights=[sum(gcd(k,i)==1 for k in range(i)) for i in range(1001)]
    margin=min((sum(sorted(max(0,weights[k]-(8*n-1).bit_length()) for k in range(n//2+1,n))[:-2])-28*n,n) for n in range(160,1000))
    assert margin[0]>0
    assert Q(162*160*39,156**2*37)<Q(115,100)
    assert Q(1000,16)-Q(5,2)-7-(Q(1,4)+Q(1,1000))*14>28
    # exp(25/4)>500, exp(7)>1000 and elementary square comparisons.
    assert sum(Q(25,4)**i/fact(i) for i in range(20))>500
    assert sum(Q(7)**i/fact(i) for i in range(20))>1000
    assert (Q(300*4,25)-3)**2>2000
    record('alternating_and_rank',dict(candidates=len(opts),min_totient_margin=margin,subset_omissions=len(small)+1))
def flat(s,a):
    # Change basis Phi_k(x^a) to signed products of (1-x^j).
    c=Counter()
    for k,v in idx(s).items():
        for i in divs(k):
            d=factor(k//i)
            if all(x==1 for x in d.values()):c[i*a]+=v*(-1)**len(d)
    return {i:z for i,z in c.items() if z}
def low_congruences():
    pairs=tests=equal=0
    allx=[(x,p,h) for x,p,h in powers(65536) if x<=17+3060*h]
    assert 65536>17+3060*16
    for s in I:
        for t in rows(4):
            a,b=Q(top(t),top(s)).as_integer_ratio()
            gap=a*nu(s)-b*nu(t)
            if t==s or gap<0:continue
            pairs+=1
            A,B=flat(s,a),flat(t,b)
            if not gap and (idx(s).get(1,0)-idx(t).get(1,0))%2==0:
                equal+=1
                j=min(i for i in A.keys()|B.keys() if A.get(i,0)!=B.get(i,0))
                assert abs(A.get(j,0)-B.get(j,0))==1
            for x,p,h in allx:
                q,u=x**a,x**b
                if q<cutoff(s) or not ok(s,p,a*h) or not ok(t,p,b*h):continue
                # Deliberately use the larger factor 6*b*h*z here.
                z=center(t,u); O=6*b*h*z
                assert O%outer(t,p,b*h)==0
                if gap and x**gap>O:continue
                if not gap and x>z+center(s,q)*O:continue
                tests+=1
                N,M=size(s,q),size(t,u)
                assert N<=M or N%M or O%(N//M),(s,t,q,u,N//M)
    assert pairs==234
    record('low_congruences',dict(pairs=pairs,same_sign_equal_part=equal,overinclusive_tests=tests))
def low_endpoints():
    for Q0,d,z,C,K,L in [(1024,2,3,4,13,42),(1024,4,1,128,65,66),(2048,6,3,128,200,603)]:
        assert z*C*(Q0+1)**d<2*(K+1)*(Q0-1)**d
        assert (Q0-1)**d>z*C*L**d
    assert 63**12>252*2**10*65**7 and 63**24>2**32*65**8
    for s in I:
        q=cutoff(s)
        d=nu(s)+sum(phi(i)*v for i,v in idx(s).items())
        A=2 if s in ('Sz','R') else 4
        U={'Sz':2*q,'R':q*q+1,'E7':2**10*(q+1)**7,'E8':2**32*(q+1)**8}.get(s,
          (4*(q+1)**2 if d<=14 else 128*(q+1)**(6 if d==78 else 4)))
        assert q**d>A*4*(1+d*(q.bit_length()-1))*U**3
        k=1 if d<=14 else 2
        assert (q**k//4)**(q**k//4)>4*q**d and k*q**k//4>d
        if s in ('E7','E8'):
            deg=(2,6,8,10,12,14,18) if s=='E7' else (2,8,12,14,18,20,24,30)
            assert max(phi(i)*e for i,e in idx(s).items())<=(7 if s=='E7' else 8)
            assert max(p**v for p,v in factor(prod(deg)).items())<=(2**10 if s=='E7' else 2**32)
        # Uniformized correction factors, inclusive of small Ree and Suzuki.
        # In high exceptional types there are <=8 factors of degree >=2.
        exponent=d-nu(s) if s not in ('E7','E8') else 8
        assert (q-1)**exponent*A>q**exponent*({'L3':3,'U3':3,'S4':2,'E6':3,'2E6':3,'E7':2}.get(s,1))
        assert (q+1)**exponent<2*q**exponent
    record('low_endpoints',dict(cross=13,modulus=3))

def cases(last):
    for n in range(3,160):
        if last:
            yield 'S',n
            if n%2==0:yield 'D+',n
        elif n>=4:
            for k in ['L','U','D-']+(['D+'] if n%2 else []):yield k,n
@cache
def blockset(k,n):
    s=name(k,n)
    # Select by shortest usable length. Only the extra D+ length has two copies.
    h=top(s)//2
    z={i for i in idx(s) if i>2 and i//gcd(i,2)>n//2}
    if k=='D+':z.add(n)
    H={i for i in z if i//gcd(i,2)==h}
    assert H==({2*h,h} if h%2 else {2*h})
    assert len(z)>=3 and z-H
    @cache
    def supports(i):
        return {(a,sign) for a in range(1,n+1) for sign in (1,-1)
            if (a%i==0 if sign==1 else 2*a%i==0 and a%i!=0)}
    for e in z:
        assert idx(s)[e]==(2 if k=='D+' and e==n else 1)
        U=supports(e)
        for j in z:
            if j<=e:continue
            V=supports(j)
            assert not U&V and min(U)[0]+min(V)[0]>n
    return tuple(sorted(z)),H
def strict(s,last):
    L=[]
    for d in range(top(s),25,top(s)):
        f=d//top(s)
        for p in (2,3,5,7,11):
            if p**d>(3*d)**4 or size(s,p**f)<=CAP:continue
            L.append((s,p,f))
            for t in ALL:
                if d%top(t):continue
                b=d//top(t)
                gap=f*nu(s)-b*nu(t)
                if gap>=0:
                    if last:gap%=d
                    assert not gap or p**gap>6*b
    return L
def trans(e,A,B):
    # Field exponents in lowest terms, then order of a power.
    return e*A//gcd(e*A,B)
def survivors(s,levels,mandatory,last):
    ds=top(s); valid=[]; tests=0
    for t in ALL:
        dt=top(t)
        r=Q(nu(s),ds)-Q(nu(t),dt)
        if (r<0 or r.denominator!=1) if last else bool(r):continue
        tests+=1
        f,b=Q(dt,ds).as_integer_ratio()
        def supported(y,a):return a<=2 or a in idx(y)
        miss={e for e in levels if f*e>=b and not supported(t,trans(e,f,b))}
        if miss&mandatory or len(miss)>int(last):continue
        if any(not supported(s,trans(i,b,f)) for i in idx(t) if i>=3 and i*b>6):continue
        valid.append(t)
    assert s in valid
    return tests,sorted(set(valid)-{s})
def two_levels():
    results={};strict_list=[]; tests=0;max_start=0
    assert 2**25>75**4 and 2*25**4>26**4
    assert max(p**a for m in SP.values() for p,a in factor(2*m).items())==2**47
    assert 4*2**(47*5)<CAP**2
    for k,n in cases(False):
        s=name(k,n)
        I={n,n-1} if k=='L' else ({signed_length(n),signed_length(n-1)} if k=='U'
           else {2*n-2,2*n if k=='D-' else n})
        assert lcm(*I)==2*nu(s) and top(s)==max(I) and min(I)>=3
        for e in I:
            assert idx(s)[e]==1
            if 6%e==0:assert size(s,2**(6//e))<=CAP
        if k=='L' and 6%n==0:assert size(s,2**(12//n))<=CAP
        m=n-1 if k in ('L','U') else n
        c=2 if m==n-1 else 4
        assert 2*m<=nu(s) and 2*nu(s)>3*m
        for q in count(2):
            if q**(2*nu(s))>256*(c*(q+1))**(3*m):
                max_start=max(max_start,q);break
            assert size(s,q)<=CAP
        strict_list.extend(strict(s,False))
        v,res=survivors(s,I,I,False)
        tests+=v
        expected={'L':['D-'+str(n)],'D-':['L'+str(n)],'U':['L3'] if n==4 else [],'D+':[]}[k]
        assert res==expected
        results[s]=res
    m=sum(1+len(x) for x in results.values())
    stats=dict(parameters=len(results),equal_ratio=tests,remaining=m,strict_inputs=len(strict_list))
    assert stats==read('two_levels')['stats']
    record('two_levels',dict(stats,max_cross_start=max_start))
    report['two_levels_strict']=strict_list
    report['two_levels_distinct']={s:v for s,v in results.items() if v}
def hand(s,t,k,n):
    # Check the specified primitive prime symbolically in the common variable
    # x = p^gcd(f,b). Phi_d(x) occurs in Phi_i(x^f) iff ord(x^f)=i.
    D=top(s)
    f,b=Q(top(t),D).as_integer_ratio()
    e=16 if s=='S18' else n if k=='D+' else 4
    assert e in blockset(k,n)[0] and e!=D
    de=f*e; ds=f*D
    i=trans(e,f,b)
    assert de>=b and de>=3 and ds>=b and ds>=4
    assert trans(D,f,b)==top(t) and idx(t)[top(t)]>0
    assert (top(t)>2 or t=='L2') and (i>2 or (i==2 and t.startswith('L')))
    # e=6,n=6 can give the lone Zsigmondy exception only below the cutoff.
    a=idx(s)[e]; c=idx(t).get(i,0)
    assert a>c
    w=Q(b*nu(t),f);assert w.denominator==1
    w=int(w)
    expected={'S6':{'L2':(4,0,3),'Sz':(8,0,3)},
              'S18':{'E7':(16,0,63)},
              'D+4':{'S4':(8,0,6),'2F4':(8,0,6),'G2':(4,0,6),
                     '3D4':(8,0,6),'F4':(8,1,12),'L3':(2,1,6)}}
    if s in expected:assert (i,c,w)==expected[s][t]
    else:assert t=='L'+str(n-1) and (i,c,w)==(n//2,1,(n-1)*(n-2))
    # When c=1, check actual equality of the common factor, not just its
    # cyclotomic degree. For linear T the sole index is n/2, for F4 it is 8.
    if c:assert (8 if t=='F4' else n//2)*b==n*f
    if e==4:
        assert all(size(s,q)<=CAP for q in range(2,11))
        assert 5**4>2**9 and 101**13<10**27 and 3*(a-c)<=w
    elif e==16: assert (8+1)*3*(a-c)<=w
    else:assert 3*(n//2+1)*(a-c)<=w
    # Extra specialization at a legitimate field, including twisted restrictions.
    p=2 if t in ('2F4','Sz') else 3
    for v in range(1,150):
        q=p**(f*v); u=p**(b*v)
        if not ok(t,p,b*v) or size(s,q)<=CAP:continue
        # Check the entire primitive part for p, without factoring the huge orders.
        A=prim(de*v,p); B=prim(ds*v,p)
        assert A>1 and B>1 and gcd(A,B)==1
        M=size(t,u);N=size(s,q)
        assert M%B==0 and N%B==0 and gcd(A*B,outer(t,p,b*v))==1
        assert M%A**c==0 and N%A**a==0 and gcd(M//A**c,A)==gcd(N//A**a,A)==1
        break
    else:raise AssertionError((s,t))
    return dict(S=s,T=t,b_over_f=str(Q(b,f)),e=e,transport=i,source_copies=a,socle_copies=c,
                char_power=w,sample_p=p,sample_f=f*v,sample_b=b*v)
def last_rows():
    strict_list=[]; tests=0; results=[]
    for k,n in cases(True):
        s=name(k,n)
        B,H=blockset(k,n)
        strict_list.extend(strict(s,True))
        v,res=survivors(s,B,H,True)
        tests+=v
        for t in res:results.append(hand(s,t,k,n))
    assert tests==57956 and len(results)==86 and len(strict_list)==4
    record('last_rows',dict(pairs=tests,count=len(results),strict=strict_list))
    report['last_survivors']=results
def residue(s):return (nu(s)-1)%top(s)+1
def power_checks(k,n,q,actual):
    s=name(k,n)
    B,H=blockset(k,n)
    D=top(s); l=D//2; h=residue(s)
    assert h>=n and (h==n if n%2 else h==D)
    if q**(l-1)<=2*(2*n+1) or q**h<=1440:return False
    if len(B)<=4 and q**(h-1)<=8*(2*n+1)*(2*n*n+n)*q.bit_length():return False
    w={e:idx(s)[e]*phi(e) for e in B}
    A=(2**(n-1) if actual and not q%2 else 2**(2*n-n.bit_count()-int(k=='S')))
    nums={e:(prim(e,q) if actual else (q-1)**phi(e))**idx(s)[e] for e in B}
    dens={e:1 if actual else e**idx(s)[e] for e in B}
    a=prod(nums.values());b=prod(dens.values())
    for omit in B:
        C=set(B)-{omit}
        V=sum(w[i] for i in C)
        u=a//nums[omit];z=b//dens[omit]
        if C=={3,6} and n==4:
            assert prim(3,q)*prim(6,q)*gcd(3,q*q-1)==q**4+q*q+1
        else:
            assert V>n
            if u<=z*q**n:return False
        if omit in H: continue
        m=max(w[i] for i in C)
        for M,i,power in [((q+1)**m,m,8),(A*(q+1)**n,n,5)]:
            assert 3*(h+V)-power*i>=3
            if (u*q**h)**3<=(z*4*M.bit_length())**3 * M**power:return False
    return True
def last_bounds():
    cut={};single=[];alt=spor=loops=0
    for k,n in cases(True):
        s=name(k,n)
        B,H=blockset(k,n);D=top(s);h=residue(s)
        for e in B:
            if 6%e==0:assert size(s,2**(6//e))<=CAP
        for d in range(1,11):
            if power_checks(k,n,2**d,False):break
        else: raise AssertionError(s)
        cut[s]=2**d
        for q,p,f in powers(2**d-1):
            if size(s,q)<=CAP:continue
            assert power_checks(k,n,q,True),(s,q)
            single.append([s,q])
        for group,m in SP.items():
            for p,a in factor(2*m).items():
                for f in range(1,a//h+1):
                    q=p**f
                    N=size(s,q)
                    if N<=CAP:continue
                    spor+=1
                    if N%m: continue
                    missing={i for i in B if 2*m%prim(i,q)**idx(s)[i]}
                    assert len(missing)>1 or missing&H
        for p in (2,3,5,7,11,13,17,19):
            w=max(p,4); c=(p-1).bit_length()
            for f in count(1):
                assert f<1000
                q=p**f; mhat=3*n*(4+c*f)
                if q**phi(D)>4*D*mhat**w and p**phi(D)*mhat**w>(mhat+3*n*c)**w:break
                N=size(s,q)
                if N<=CAP:continue
                alt+=1
                lo=(p-1)*f*h+1
                assert lo>=2*w
                for m in count(lo):
                    if fact(m)//2>N or N%(fact(m)//2):break
                    loops+=1
                    assert fact(m)//fact(m-w)%prim(D,q)
    assert cut==read('last_rows')['thresholds']
    assert (len(cut),len(single),alt,spor)==(235,471,1316,244)
    record('last_bounds',dict(thresholds=dict(Counter(cut.values())),smaller_fields=len(single),alt=alt,sporadic=spor,alternating_degrees=loops))
    report['small_last_fields']=single

def deficit(a,c):
    # Edmonds-Karp with integer capacities and a separate residual network.
    N=sum(c.values()); scale=N//sum(a.values())
    assert N==scale*sum(a.values())
    r=defaultdict(Counter)
    def arc(i,j,h):
        r[i][j]=h
        r[j][i]=0
    for i,v in a.items():
        arc(0,i,v*scale)
        for j in c:
            if j%i==0:arc(i,-j,N)
    for j,v in c.items():arc(-j,None,v)
    left=N
    while True:
        before={0:0}; q=[0]
        for i in q:
            if None in before:break
            for j,h in r[i].items():
                if j not in before and h:
                    before[j]=i;q.append(j)
        if None not in before:return left
        j=None; path=[]
        while j!=0:
            path.append((before[j],j));j=before[j]
        val=min(r[i][j] for i,j in path)
        left-=val
        for i,j in path:
            r[i][j]-=val;r[j][i]+=val
def explore(raw,direct):
    db,sp=add_profiles(raw,direct,26,256)
    ref=read('search')
    counts=Counter(); matches=[]; sub=[]; cp=[]; eq={}
    sizes={g:sum(c.values()) for g,c in db.items()}
    for s in sorted(sp):
        if s.startswith('L2(') and int(s[3:-1]) not in [8,11,13,16,17]: continue
        counts['targets']+=1
        N=sizes[s]; c=db[s]; F=factor(N)
        primes={p for p in F if p*mass(c,p)>=N*(p-1)}
        cp.extend((s,r) for r in primes)
        for g,m in sizes.items():
            if m==1 or N%m or g==s: continue
            a=db[g]
            if m==N:
                counts['equal_order']+=1
                eq[s,g]=deficit(a,c)
                if not eq[s,g]:matches.append([s,g])
                continue
            if g in sp:
                counts['simple_quotients']+=1
                if a.keys()<=c.keys() and not deficit(a,c):sub.append([s,g])
            counts['product_candidates']+=1
            if not a.keys()<=c.keys():continue
            H=N//m
            if any(H%p==0 for p in F.keys()-primes):
                counts['product_prime_pruned']+=1;continue
            counts['product_profiles']+=1
            # It is enough to exhibit a missing order in this sample.
            assert any(lcm(x,d) not in c for x in a for d in divs(prod(factor(H))))
    assert counts==ref['counts'] and sorted(matches)==sorted(ref['equal_order_matches'])
    assert sorted(sub)==sorted(ref['proper_simple_quotients'])
    assert sorted(cp)==sorted(map(tuple,ref['cyclic_quotients']))
    assert not ref['product_matches'] and not ref['product_subspectra']
    for s,g,gap,N,U in ref['closest']:
        assert eq[s,g]==gap and N==sizes[s]
        assert sum(db[g][k] for k in U)-sum(v for e,v in db[s].items() if any(e%i==0 for i in U))==gap
    assert eq['L3(2)','2^3.7.3']==56 and eq['S6(3)','O7(3)']==0
    record('explore',dict(counts,matches=matches,quotients=sub))
def aliases():
    with tarfile.open(R/'ctbllib.tar.gz') as f:
        t=f.extractfile('ctbllib-1.3.11/data/ctprimar.tbl').read().decode('latin1')
    matches={}
    for g,alias in [('A8','l4(2)'),('U4(2)','s4(3)'),('L3(2)','l2(7)')]:
        assert re.search(r'\["'+re.escape(g)+r'",[^\]]*"'+re.escape(alias)+r'"',t)
        matches[g]=alias
    record('aliases',matches)
def sparse_sporadics(db):
    # Only pairs in rho(G) or rho(2,G) of revised VV Table 2.
    # For Tits the pair is taken from Table 9. No profile in the rejection.
    sparse={
      'M11':[(3,11)],'M12':[(3,11)],'M22':[(7,11)],'M23':[(7,23)],'M24':[(2,23)],
      'J1':[(7,19)],'J2':[(5,7)],'J3':[(17,19)],'J4':[(37,43)],
      'HS':[(5,11)],'McL':[(5,11)],'Suz':[(2,11),(5,7)],'Co1':[(13,23)],
      'Co2':[(5,23)],'Co3':[(5,23)],'He':[(7,17)],'Ru':[(13,29)],'ON':[(19,31)],
      'HN':[(2,19)],'Ly':[(37,67)],'Th':[(19,31)],'Fi22':[(2,13),(5,7)],
      'Fi23':[(17,23)],'F3+':[(23,29)],'B':[(31,47)],'M':[(59,71)],
      "2F4(2)'":[(3,5)]}
    assert sparse.keys()==SP.keys()
    certificates={}
    for g,pairs in sparse.items():
        N=SP[g]; F=factor(N)
        missing={p*r for p,r in pairs}
        E={p*r for p,r in combinations(F,2)}-missing
        assert all(p in F and r in F and p!=r for p,r in pairs)
        v,u,w=test_target(g,N,F,E,{},only_prime=True)
        assert not (missing & db[g].keys())
        certificates[g]=dict(non_edges=pairs,forced=u,action=w)
    record('sparse_sporadics',dict(labels=len(sparse),non_edges=sum(map(len,sparse.values()))))
    report['sparse_certificates']=certificates

def regressions():
    # Check the exact two local repairs and stress the small-field conventions.
    assert vp(4**2-1,3)+vp(4**3-1,3)-2*vp(4-1,3)==1
    assert vp(fact(2),3)==0 and vp(fact(3),3)==1
    assert outer('U159',2,3)==2*3*gcd(159,9)
    assert outer('D-159',2,3)==6 and 3%6!=0
    assert all(6*3*center(s,8)%outer(s,2,3)==0 for s in ALL if ok(s,2,3))
    tests=0
    for q in (2,3,4,5,7,8,9):
        for i in range(3,31):
            v=prod(r**a for r,a in factor(q**i-1).items() if mult_order(q,r,i)==i)
            assert v==prim(i,q) and (v==1)==((q,i)==(2,6))
            tests+=1
    for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,31,32,49,64,81,121,125,127,128,257):
        N=size('L2',q)
        c=psl(q)
        d=gcd(2,q-1)
        blocks=(q,(q-1)//d,(q+1)//d)
        assert prod(blocks)*d==N and all(gcd(a,b)==1 for a,b in combinations(blocks,2))
        for b in blocks:
            assert prod(r**vp(N,r) for r in factor(b))<=q+1
            assert 2*sum(v for j,v in c.items() if gcd(j,b)>1)<N
    assert all(len(factor(m))<=15 for m in SP.values())
    assert all(fact(max(p for p in PR if p<=n))//2>n**(n.bit_length()-1) for n in range(29,64))
    assert all(sum(1 for i in range(n//2+1,n+1) if i%2)>=40 for n in range(160,1000))
    record('regressions',dict(primitive_tests=tests,PSL2_fields=23,field_factor=True,factorial=True))

def main():
    regressions()
    aliases()
    db,direct=build_db()
    sparse_sporadics(db)
    explore(db,direct)
    x,y=add_profiles(db,direct)
    verified=exact_sieve(x,y)
    through12(x,verified)
    alternating()
    low_endpoints()
    low_congruences()
    finite_low(x,verified)
    through60(x,verified)
    record('primes_above_64_bits',sorted(big))
    two_levels()
    last_rows()
    last_bounds()
    (ROOT/'independent_results.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print('All independent checks completed.',flush=True)
if __name__=='__main__':main()
