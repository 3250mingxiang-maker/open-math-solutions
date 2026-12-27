"""Independent exact tests for the derangement manuscript, zero candidate imports.
Runs from any directory with Python 3.12 + SymPy and the local CTblLib
archive. No network calls. Run weyl_classes.py separately for the
independent proof of the E7/E8 class parameters used by the lattice checks.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from fractions import Fraction as Q
from math import gcd,lcm,factorial as fac,prod,isqrt,comb
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
import re,tarfile,json,hashlib
from itertools import product,combinations
import sympy as sy
from sympy.utilities.iterables import partitions as symparts
assert __debug__
R=Path(__file__).resolve().parent
T=Q(89,325)
@cache
def div(n): return tuple(map(int,sy.divisors(n)))
@cache
def phi(n):return int(sy.totient(n))
@cache
def pp(n):return n>=2 and len(sy.factorint(n))==1
@cache
def small(d):
    return next(p for p in range(d+1,5000,d) if sy.isprime(p))
@cache
def partitions(n):
    return tuple(tuple(sorted(Counter(p).elements())) for p in symparts(n))
def z(part):return prod(d**m*fac(m) for d,m in Counter(part).items())
def counts():
    tar=R/'ctbllib-1.3.11.tar.gz'
    assert hashlib.sha256(tar.read_bytes()).hexdigest()=='f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434'
    expected={
    "2F4(2)'":(8,'89/325'),'L3(2)':(2,'2/7'),'L3(4)':(8,'2/7'),'U3(3)':(4,'39/112'),'U3(5)':(8,'25/63'),
    'U4(2)':(5,'31/80'),'U4(3)':(12,'9559/23328'),'U5(2)':(6,'1168/2673'),'U6(2)':(16,'67559/168960'),
    'S4(4)':(7,'3263/8160'),'S4(5)':(8,'599/1300'),'S6(2)':(8,'4321/13440'),'S6(3)':(10,'8836/22113'),
    'S8(2)':(11,'3547381/10967040'),'O7(3)':(15,'1022501/2274480'),'O8+(2)':(17,'991/2025'),
    'O8-(2)':(8,'167663/342720'),'O8+(3)':(27,'126054481/251942400'),'G2(3)':(10,'27145/66339'),
    'G2(4)':(8,'36493/96768'),'G2(5)':(7,'156517/406875'),'3D4(2)':(9,'7505/17199'),
    'F4(2)':(14,'676499/1461915'),'2E6(2)':(4,'1533373944787/2826901389312')}
    cen={};mx={};maps=defaultdict(list); notes=[]
    # Read GAP's literal ordinary table records, allowing brackets in quoted names,
    # whitespace before lists, and multilines. No GAP expressions are executed.
    with tarfile.open(tar,'r:gz') as f:
        for m in f:
            if '/data/cto' not in m.name or not m.name.endswith('.tbl'): continue
            s=f.extractfile(m).read().decode('latin1').replace('\\\n','')
            for block in re.split(r'(?m)(?=^(?:MOT|ARC|ALF)\()',s):
                if not block.startswith(('MOT(','ARC(','ALF(')):continue
                try: name=block.split('"',2)[1]
                except IndexError:continue
                if block.startswith('MOT') and name in expected:
                    c=re.search(r'\]\s*,\s*\[\s*(\d+(?:\s*,\s*\d+)*)\s*\]',block)
                    assert c,name
                    cen[name]=[int(v) for v in c[1].split(',')]
                    if name=='U4(3)':
                        powers=re.findall(r'\[([\d,\s]+)\]',block[c.end():].split(']]',1)[0]+']]')
                        sq,cube=([int(x)-1 for x in a.split(',')] for a in powers[:2])
                        assert len(sq)==len(cube)==20
                        def ord23(i):
                            hits=[]
                            for u in range(8):
                                k=i
                                for v in range(6):
                                    if k==0:hits.append(2**u*3**v)
                                    k=cube[k]
                                i=sq[i]
                            return min(hits)
                        assert [ord23(i) for i in range(14,20)]==[8,9,9,9,9,12]
                if block.startswith('ARC') and name in expected and re.match(r'ARC\("[^"]+",\s*"maxes"',block):
                    mx[name]=re.findall('"([^"]+)"',block.split(');',1)[0])[2:]
                if block.startswith('ALF'):
                    a=re.match(r'ALF\("([^"]+)",\s*"([^"]+)",\s*\[([0-9,\s]+)\]',block)
                    if a and a[2] in expected:
                        arr=[int(x) for x in a[3].split(',')]
                        if arr[0]==1 and arr.count(1)==1:
                            maps[a[2],name].append((arr,block[a.end():].split(');',1)[0][:220]))
    mx['2E6(2)']=['O10-(2)','Fi22','2E6(2)M8','2E6(2)M9']
    repeated={'L3(2)':{'Symm(4)':2},'L3(4)':{'2^4:A5':2},
              'U4(3)':{'A7':2,'U4(3)M12':2,'A6.2_3':2,'L3(4)':2},
              'S6(3)':{'L2(13)':2}}
    data=[]
    for g,(k,v) in expected.items():
        C=cen[g]; a=C[0]
        assert all(a%c==0 for c in C) and sum(a//c for c in C)==a
        assert len(set(mx[g]))==k,(g,mx[g])
        assert {h:n for h,n in Counter(mx[g]).items() if n>1}==repeated.get(g,{}),g
        values=[]
        for h in sorted(set(mx[g])):
            assert maps[g,h],(g,h)
            for m,why in maps[g,h]:
                assert set(m)<=set(range(1,len(C)+1))
                delta=Q(a-sum(a//C[i-1] for i in set(m)),a)
                values.append(delta)
                data.append([g,h,mx[g].count(h),str(delta),why])
                if delta==T:
                    assert g=="2F4(2)'" and h=="2^2.2^8:s3"
                    assert [i for i in range(1,len(C)+1) if i not in m]==[8,14,17,18]
                    assert a==17971200 and delta*a==4921344
        assert min(values)==Q(v),(g,min(values))
        print('CTbl',g,len(mx[g]),len(set(mx[g])),len(values),min(values),[x for x,y in Counter(mx[g]).items() if y>1])
    assert len(expected)==24 and len(data)==232
    (R/'fusion-audit.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    print('Targeted fusion minima OK',len(expected),len(data))
def elementary():
    # BW's PSp4(7) row.
    sp=7**4*(7**2-1)*(7**4-1)
    assert sp==276595200 and 4*sp<2**276
    assert 4*7920<3**10 and 4*2*10**8<7**15
    assert Q(1,50)+Q(1,10)+Q(2,13)==T
    assert Q(2197,7425)>T and Q(13,45)>T
    assert Q(1,6)+Q(2,11)>T
    for q in range(4,1000):
        if not pp(q):continue
        a,b=(q-1)//gcd(2,q-1),(q+1)//gcd(2,q-1)
        assert gcd(a,b)==1
        if q not in (4,5,9,11) and q*(q*q-1)%5==0:
            assert 1-sum(Q(sum(phi(d) for d in [1,2,3,5] if t%d==0),2*t) for t in (a,b))>T
        for e in [-1,1]:
            m=(q*q+e*q+1)//gcd(3,q-e)
            assert gcd(m,q*(q*q-1))==1 and all(r%3==1 for r in sy.factorint(m))
            if q>=7:
                assert m>q+isqrt(q)+1
    for q in [2,3,4,5,7,8,9,11,13,16,17,19,25,27,31,32,49,64,81,121,125,128]:
        for d in range(3,21):
            m=int(sy.cyclotomic_poly(d,q))
            y=prod(p**a for p,a in sy.factorint(m).items() if sy.n_order(q,p)==d)
            assert m%y==0 and d%(m//y)==0
            if y<=2*d+1:
                assert (q,d) in {(2,6),(2,4),(2,10),(2,12),(2,18),(3,4),(3,6),(5,6),(2,3),(2,8),(2,20),(4,3),(4,6)}
    # Actual small linear supplements and the repeated labels.
    assert Q(110,605)+Q(2*phi(91),182*6)==Q(314,1001)>T
    assert Q(126,127*7)+Q(72,73*9)+Q(phi(1023),10230)>Q(3,10)
    assert Q(16,68)+Q(phi(63),189)>T and Q(6,31)+min(Q(1,5),Q(4,21))>Q(37,100)
    assert Q(1,8)+Q(4,27)+Q(1,12)>T
    assert [(t,x,y) for t in range(1,7) for x in div(7*t) for y in div(13*t)
            if x>1 and y>1 and x%13==1 and y%7==1]==[(6,14,78)]
    assert 14*12+78*6>91*6
    for q in (3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,125):
        u=lambda j:q**j-(-1)**j
        assert lcm(u(3),u(4))>q**5
        assert lcm(u(3),u(4),(q*q+q+1)//gcd(q-1,3))>gcd(6,q+1)*q**6
        for m in (5,7):assert lcm(u(m),u(2*m-2))>(q+1)*q**(2*m)
    for q,j,m in [(5,5,51840),(5,3,51840),(5,5,8*3265920),(11,5,8*3265920),
                  (3,7,887040),(3,9,887040),(5,9,2*4585351680),(5,11,2*4585351680),(5,13,2*4585351680)]:
        a=[p for p in sy.factorint(q**j+1) if sy.n_order(q,p)==2*j]
        assert a and all(m%p for p in a)
    for q,j,p in [(5,4,13),(11,4,61),(3,8,41),(5,12,601)]:
        assert sy.n_order(q,p)==j
    print('Basic tests and missing BW row OK. Aut(PSp4(7)) =',sp)



def small_cases():
    # Odd and even permutations. Direct unordered conjugacy classes.
    isolated=[]
    for n in range(8,32):
        L=Q(0)
        for p in partitions(n):
            if (n-len(p))%2:continue
            if any(3<=j<=n-3 and sy.isprime(j) and sum(d%j==0 for d in p)==1 for j in p):
                L+=Q(2,z(p))
        isolated.append((L,n))
        assert L>T
        if n==12:assert L==Q(12029,42525)
    assert min(v for v,n in isolated if n>=14)==Q(729517414,1915538625)
    # Characterize wreath-product types by removing a part containing
    # the largest cycle and testing its block orbit by backtracking.
    @cache
    def block(a,p):
        if not p:return True
        last=p[-1]
        for r in div(last):
            if last//r>a or r*a>sum(p):continue
            for u in partitions(a-last//r):
                sub=Counter([last]+[r*k for k in u])
                if sub<=Counter(p) and block(a,tuple((Counter(p)-sub).elements())):return True
        return False
    for a,b in [(3,5),(3,7),(3,9),(5,3),(7,3)]+[(a,n//a) for n in range(5,14) for a in div(n)[1:-1]]:
        v=sum(Q(2,z(p)) for p in partitions(a*b) if (a*b-len(p))%2==0 and not block(a,p))
        assert v>Q(37,100)
        if a*b>=14: print('wreath exception',a,b,v)
    # Verify the dyadic transition by exact harmonic sums, no decimal cutoffs.
    h=[Q(0)]
    for m in range(1,1000):h.append(h[-1]+Q(1,m))
    for i,lo in enumerate((17,19,23,29,37,43,59,71),8):
        l=2**i
        ps=list(sy.primerange(lo,l-2))
        x=sum(Q(1,p) for p in ps)
        bd=x-x*x/2-x/(l-1)-sum((h[(2*l-1)//p-1]+Q(1,2))/p**2 for p in ps)
        assert bd>Q(372077,10**6)
    # log(y) via the power series for 2 atanh((y-1)/(y+1)).
    def loglo(y):
        x=(y-1)/(y+1)
        return 2*sum(x**i/i for i in range(1,101,2))
    assert loglo(Q(5,2))-(Q(5,2)*Q(125506,10**5)-1)/(16*loglo(Q(2)))-Q(3,65534)>Q(71,100)
    assert 84**5<65536**2 and (2+Q(3,5)*16*Q(694,1000))/84<Q(105,1000)
    assert Q(895,1000)*Q(71,100)-Q(71,100)**2/2-Q(71,100)/65535>Q(37,100)
    # Direct cyclic exponent enumeration for all q=2 interior exceptions.
    for unit,n,k,ans in [(1,4,2,'19/45'),(1,5,2,'21/55'),(1,6,2,'752/2079'),
                         (1,6,3,'202/385'),(1,8,2,'221879/603075'),(0,4,2,'2347/5355')]:
        W=Counter();mass=Counter()
        for p in partitions(n):
            dist={(frozenset([0]),0):Q(1,z(p))}
            for j in p:
                avail=Counter()
                for s in ([(-1)**j] if unit else [1,-1]):
                    r=2**j-s
                    for a in range(r):
                        order=r//gcd(r,a)
                        if unit:
                            d=next(i for i in div(j) if ((-2)**i-1)%order==0)
                            det=a*(-1)**(j+1)%3
                        else:
                            d=next(i for i in div(j) if (2**i-1)%order==0 or (2**i+1)%order==0)
                            det=0
                        avail[d,det]+=Q(1,r if unit else 2*r)
                nxt=Counter()
                for (s,b),w in dist.items():
                    for (d,c),v in avail.items():
                        nxt[frozenset(x+y for x in s for y in range(0,j+1,d)),(b+c)%3]+=w*v
                dist=nxt
            for (s,b),w in dist.items():
                mass[b]+=w
                if k not in s:W[b]+=w
        assert sum(mass.values())==1 and min(W[b]/mass[b] for b in mass)==Q(ans)
    print('Alternating exceptions, cutoff and q=2 subspace rows OK')
    # Large-rank boundary checks
    assert min(sum(Q(2,2*j+1) if j%2 else Q(1,j+1) for j in range(n//2+1,n+1) if j%b and j!=6)
               +(Q(n-2,n)*Q(2,n+1) if b==2 and n%4==2 else 0)
               for n in range(4,64) for b in sy.factorint(n) if b<n)==Q(2,7)
    assert min((sum((1-Q(3,4*j+2))/(2*j) for j in range(n//2+1,n)) for n in range(20,512)))>T
    assert Q(2,3)*Q(69,100)-Q(1,6)-Q(9,512)>T
    # Weight distribution of ordinary partitions and ideal signed model.
    vals=[]
    for n in range(3,20):
        correction=sum((Q(4 if j==n else 1,j)*sum(Q(32**d,32**j-1) for d in div(j)[:-1]) for j in range(2,n+1)),Q(0))
        for t in ([None] if n==3 else [None,0,1]):
            hit=Counter()
            for p in partitions(n):
                w=Q(1,z(p))
                sums={0}
                for j in p:sums|={x+j for x in sums}
                for k in range(1,n//2+1):
                    if k not in sums:hit[k]+=w
                # No odd negative multiplicity for d>=2 costs a factor of
                # two per distinct length; if no 1, it forces positive type.
                bad=Q(1,2**len(set(p)-{1}))
                if 1 not in p and t is not None:bad*=2*(t==0)
                hit[0]+=w*(1-bad)
            vals.append((min(hit[k] for k in range(n//2+1))-correction,n,t))
    assert min(x[0] for x in vals)==Q(78569069,286024200)>T
    print('Ideal orthogonal with correction',min(x[0] for x in vals))
@cache
def support(j,b):
    return frozenset(i for i in div((1+b)*j) if i>2 and (not b or j%i))
def dt(t,n):return 2*n+(t=='B')
def rank(d):return d//gcd(2,d)
@cache
def degrees(t,n):
    return frozenset().union(*(support(j,b) for j in range(1,n+1) for b in (0,1)
                    if j<n or t in ('B','S') or b==(t=='-')))
@cache
def splitparts(n):
    # Split each multiplicity binomially, with weight 1/z for unsigned types.
    A=[]
    for p in partitions(n):
        ms=Counter(p)
        den=z(p)*2**len(p)
        for neg in product(*(range(m+1) for m in ms.values())):
            r=[];a=1
            for (j,m),b in zip(ms.items(),neg):
                a*=comb(m,b)
                r.extend([(j,0)]*(m-b)+[(j,1)]*b)
            A.append((tuple(r),sum(neg)%2,Q(a,den)))
    assert sum(w for s,b,w in A)==1
    return A
def signedtypes(t,n):
    for p,b,w in splitparts(n):
        if t in 'SB':yield p,w
        elif b==(t=='-'):yield p,2*w
def symavg(t,n,c):
    # Ordinary partitions, convolve sign parity. No Fourier recurrence.
    ans=0
    for p in partitions(n):
        u,v=1,0
        for j in p:
            a,b=c[j]
            u,v=u*a+v*b,u*b+v*a
        ans+=((u+v) if t in 'SB' else 2*(v if t=='-' else u))/(z(p)*2**len(p))
    return 1-ans
@cache
def missing(t,n,E):
    # Direct integer count on cycles indexed by sets of supports.
    c={j:[Q(1,prod(small(d) for d in support(j,b)&E)) for b in (0,1)] for j in range(1,n+1)}
    return symavg(t,n,c)
@cache
def primitive(q,d):
    return prod(int(p)**int(a) for p,a in sy.factorint(q**d-1).items() if sy.n_order(q,p)==d)
def geometry():
    rows=[];full=0
    for t in 'SB+-':
        for n in range(3 if t in 'SB' else 4,5 if t=='S' else 20):
            E=degrees(t,n)
            L=frozenset(e for e in E if 2*rank(e)>n and not (t in '+-' and n>=5 and e==6))
            rows.append((missing(t,n,L),t,n,'blocks'))
            tests={'B':['gl'],'S':['u','gl','o'],'+':['o'] if n==4 else ['u','gl','o'],'-':['u','gl','o']}[t]
            D=dt(t,n)
            tests.extend(b for b in sy.factorint(D) if b%2 and b<D and (t,n)!=('S',3))
            for k in tests:
                b=k if isinstance(k,int) else 2
                def ok(e):
                    if k=='gl':return e%2==0
                    if k=='u':return e%4!=2
                    if k=='o':return e%4!=0
                    return e%b and (b-1)%e
                U={e:(3 if e==6 and t in '+-' and n>=5 else small(e)) for e in E if ok(e)}
                y=Q(0)
                for j in range(n//2+1,n+1):
                    for s in (0,1):
                        if j==n and t in '+-' and s!=(t=='-'):continue
                        e=2*j if s else j
                        if not s and j%2==0:continue
                        if e in U:y+=(1-Q(1,U[e]))/(j if t in '+-' and j==n else 2*j)
                if y<=T:
                    full+=1;y=0
                    for p,w in signedtypes(t,n):
                        counts=Counter(e for j,s in p for e in support(j,s))
                        a=prod(U[e] for j,s in p for e in support(j,s) if e in U and counts[e]==1 and j//rank(e)%b)
                        y+=w*(1-Q(1,a))
                rows.append((y,t,n,str(k)))
    assert len(rows)==209 and full==21 and min(rows)==(Q(38890164,140590927),'B',16,'3')
    print('Geometry',len(rows),'full',full,'worst',min(rows))


@cache
def count_cycles(t,n,weights):
    """Count labelled signed permutations with additional integer multiplicities
    by adjoining j-cycles as unordered sets of disjoint cycles."""
    dp=[(1,0)]+[(0,0)]*n
    for j,(a,b) in enumerate(weights,1):
        old=dp[:]
        for m in range(j,n+1):
            # exactly h new j-cycles, choose and cyclically order their supports
            x,y=old[m];u,v=1,0;mult=1
            for h in range(1,m//j+1):
                left=m-j*h
                me=comb(left+j,j)*fac(j-1)
                mult=mult*me//h
                u,v=u*a+v*b,u*b+v*a
                r,s=old[left]
                x+=mult*(u*r+v*s)
                y+=mult*(v*r+u*s)
            dp[m]=x,y
    u,v=dp[n]
    return (u+v if t in 'SB' else 2*(v if t=='-' else u))
def weighted(t,n,coeff):
    L=lcm(*(2*v.denominator for r in coeff for v in r))
    # Replace one j-cycle with L^j decorations before restricting them.
    W=tuple(tuple(int(x*L**j/2) for x in r) for j,r in enumerate(coeff,1))
    return Q(count_cycles(t,n,W),fac(n)*L**n)
@cache
def lost(t,n,E):
    return 1-weighted(t,n,[[Q(1,prod(small(d) for d in E&support(j,b))) for b in (0,1)] for j in range(1,n+1)])
def binary():
    total=0;mins=[]
    for n in range(7,20):
        for t in '+-':
            E=degrees(t,n)-{6}
            # Enumerate divisibility-maximal feasible sets of present degrees,
            # without looking at probabilities until all subsets are generated.
            yes=[(1,frozenset())]
            for d in sorted(E,reverse=True):
                r=primitive(2,d)
                assert r>1 and all(gcd(r,primitive(2,e))==1 for e in E if e!=d)
                yes+=[(m*r,S|{d}) for m,S in yes if m*r<4**n]
            top=[E-S for m,S in yes if all(m*primitive(2,d)>=4**n for d in E-S)]
            total+=len(top)
            low=min((lost(t,n,e),tuple(sorted(e))) for e in top)
            assert low[0]>T,(t,n,low)
            mins.append((low[0],n,t,low[1]))
    assert lost('+',12,frozenset([7,8,11]))==Q(52794,192763)
    print('Binary maximal feasible sets',total,'independent minimum',min(mins),'threshold gap of paper leaf',Q(52794,192763)-T)
    # Odd-field GM including small-order supplements.
    g=[];extra=[]
    for n in range(6,20):
        for t in ('B' if n==6 else 'B+-'):
            def bad(j,b,e):
                d=2*j
                v=Q(1)
                if b and d>n:
                    v=Q(3*d+1,(d+1)*(2*d+1)) if sy.isprime(d+1) and sy.isprime(2*d+1) else Q(1,d+1)
                if e in support(j,b):v=min(v,Q(1,small(e)))
                return v
            def val(e):
                return 1-weighted(t,n,[[bad(j,b,e) for b in [0,1]] for j in range(1,n+1)])
            v=val(None)
            if v>T:g.append((v,t,n));continue
            assert t=='+' and n in (8,10,12)
            assert all(prod(primitive(q,d) for d in range(3,n+1))>2*q**(2*n) for q in range(3,32) if pp(q))
            assert 31**sum(phi(i) for i in range(3,n+1))>fac(n)*32**(2*n)
            extra.extend((val(e),n,e) for e in range(3,n+1))
    assert min(g)[0]==Q(361276297,1298774925) and min(extra)[0]==Q(18877,62205)
    print('Generic and extra GM',min(g),min(extra))
@cache
def order_mass(t,n,q,m):
    # Spin constraint. Given the allowed coordinates, spin is unbiased unless
    # all chosen cyclic subgroups consist of squares. Add that all-square term.
    def term(s):
        A=[]
        for j in range(1,n+1):
            r=[]
            for v in (q**j-1,q**j+1):
                i=v//gcd(v,m)
                r.append(Q(int(not s or i%2==0),i))
            A.append(r)
        return weighted(t,n,A)
    return term(False)+(term(True) if q%2 and t!='S' else 0)
def order_test(t,n,q,ms):
    # Enumerate allowed maximal numbers and use recursive union subtraction.
    # A list may share many nested subgroups.
    @cache
    def union(M):
        if not M:return 0
        u,*v=M
        rest=tuple(x for x in v if u%x)
        return order_mass(t,n,q,u)+union(rest)-union(tuple(sorted({gcd(u,x) for x in rest},reverse=True)))
    return 1-union(tuple(sorted(set(ms),reverse=True)))
def fixed():
    # BHR Ch.8 target multiples reconstructed from the covering groups.
    table={'S6':[2*604800,2*1092,4*6048,2*2520,4*168,4*60],
           'S8':[2*2448,4*360,4*168], 'B7':[2**9*3*15*63],
           '+8':[2*174182400,2*64*65*7],'-8':[], 'B9':[2448,3*504],
           'B11':[2*5616]}
    for s in '+-':
        table[s+'10']=[2*443520,2*660,2*20160]
        table[s+'12']=[4*5616,4*95040,2*1092,2*660]
    skips={'S6':[2,3],'S8':[2],'+8':[2,3],'-8':[2],'B7':[3]}
    tails=[];rows=[]
    for t in 'SB+-':
        for n in range(3 if t in 'SB' else 4,5 if t=='S' else 20):
            D=dt(t,n); name=t+str(D)
            M=table.get(name,[])[:]
            perm=2*lcm(*range(1,D+3))
            if t!='S':M.append(perm)
            if D in (8,16,32):M.append(2**(2*D)*prod(4**j-1 for j in range(1,D.bit_length())))
            for m in M:
                F=sy.factorint(m)
                for u in (3,4,5,7,8,12,16,24):
                    lostdegrees=frozenset(e for e in degrees(t,n) if (u-1)**phi(e)>e*prod(p**a for p,a in F.items() if p%e==1))
                    if lost(t,n,lostdegrees)>T:break
                else:raise AssertionError((name,m))
                tails.append(u)
                for q in range(2,u):
                    if not pp(q) or (t=='B' and q%2==0) or q in skips.get(name,[]):continue
                    if m==887040 and q!=7:continue
                    v=order_test(t,n,q,[m])
                    if name=='S6' and q==5 and m==2184:v=order_test(t,n,q,[12,14,26])
                    if v<=T and m==perm:
                        assert q==2
                        v=order_test(t,n,q,[lcm(*p) for p in partitions(D+2)])
                        if v<=T:
                            assert name=='-10'
                            v=signature(n,t)
                            assert v==Q(136801,309825)
                    assert v>T,(name,q,m,v)
                    rows.append((v,name,q,m))

    assert (len(tails),max(tails),len(rows),min(rows)[0])==(85,24,132,Q(147,533))
    print('Fixed',len(tails),max(tails),len(rows),min(rows))
    assert order_test('S',3,3,[12,14,26])==Q(111,280)
    assert order_test('-',5,2,[gcd(lcm(*p),95040) for p in partitions(12)])==Q(1499,3927)
    for ms,a in [([16,20,24],'17/60'),([8,10,12],'9/20'),([8,10,12,14],'9/20')]:
        assert min(order_test('S',2,q,ms) for q in range(7,32) if pp(q))==Q(a)>T
    for q in (5,7):assert order_test('S',3,q,[3*(q**3-1),3*(q**3+1)])>T
    for t,q in [('S',4),('S',5),('B',5)]:
        assert order_test(t,3,q,[q*q-1,q*q-q+1,q*q+q+1])>T
    assert Q(4,17)+Q(8,15)*Q(3,5)/4>T
    # 34 binary BW rows and two odd Co1 rows.
    C=lambda n,q:prod(q**(2*i)-1 for i in range(1,n+1))
    M=[('-',14,145926144000),('+',12,4157776806543360000),('+',11,42305421312000),
        ('+',11,2*898128000),('+',10,8*3265920),('-',7,2*4245696)]
    A=[(n,6*prod(2**j-s**j for j in range(2,d+1))) for n,d in [(7,4),(12,5),(17,6),(10,6)] for s in (-1,1)]
    A+=[(18,4*C(3,4)),(7,2*C(3,2)),(13,2*C(4,2)),(8,2*C(4,2)),
        (16,4*63*C(5,2)),(13,2*3*63*255*4095)]
    M.extend((t,n,m) for n,m in A for t in '+-')
    assert len(M)==34 and min(order_test(t,n,2,[m]) for t,n,m in M)==Q(9810297,24208613)>T
    for q in (3,5):assert order_test('+',12,q,[2*4157776806543360000])>T
    print('BHR small lists, 34 binary BW rows, odd Co1 OK')
def signature(n,t):
    perm=set()
    for m in [2*n+1,2*n+2]:
        for p in partitions(m):
            a=Counter()
            for j in p:
                b=j&-j
                for d in div(j//b):a[d]+=b*phi(d)
            a[1]-=m-2*n
            perm.add(tuple(sorted(a.elements())))
    v=0
    for p,w in signedtypes(t,n):
        ds=[2**j-(-1)**b for j,b in p]
        den=prod(ds)
        for x in product(*(div(a) for a in ds)):
            y=tuple(sorted(d for d,(j,b) in zip(x,p) for _ in range(2*j)))
            if y not in perm:v+=w*Q(prod(phi(d) for d in x),den)
    return v




def bounded_divs(L,cap):
    # Fix exponents of the small primes first. The remaining large primes
    # need no processing once even the next prime would exceed the budget.
    pe=sorted((int(p),int(a)) for p,a in sy.factorint(L).items())
    def step(m,i):
        yield m
        for j in range(i,len(pe)):
            p,a=pe[j]
            if p*m>=cap:break
            t=m
            for _ in range(a):
                t*=p
                if t>=cap:break
                yield from step(t,j+1)
    return step(1,0)

def classical_orders():
    # Directly count determinant-one coordinates in a product of cyclic
    # groups by the size of their image in the determinant group of order 3.
    def uni(n,m):
        v=[0]+[2**j-(-1)**j for j in range(1,n+1)]
        a=[0]+[gcd(m,x) for x in v[1:]]
        x=0
        for p in partitions(n):
            image=1 if all((v[j]//a[j])%3==0 for j in p) else 3
            x+=Q(3*prod(a[j] for j in p),image*z(p)*prod(v[j] for j in p))
        return 1-x
    res=[]
    for n in range(7,17):
        h=gcd(n,3)
        L=lcm(*(2**j-(-1)**j for j in range(1,n+1)))
        # Test all divisors, even nonmaximal ones.
        D=list(bounded_divs(L//h,2**n))
        assert len(set(D))==len(D)==[17,28,44,76,100,155,224,315,377,592][n-7]
        res.extend((uni(n,h*d),n,h*d) for d in D)
    assert min(res)==(Q(1537,3311),7,45)
    extra=[(9,2*3420),(9,2*50232960),(9,12*20160),(10,2*13685760),
           (11,fac(11)),(12,2*448345497600),(15,6*9196830720)]
    # Minus type D5(2) order by elementary order formula.
    extra.append((16,2*2**20*33*prod(4**j-1 for j in range(1,5))))
    assert min(uni(n,gcd(n,3)*m) for n,m in extra)>Q(464,1000)
    D=extra[-1][1]
    assert D==50030759116800
    # BW Table 1 puts A11 at dimension 16, not 11. BW Table 2 includes
    # L4(4) there as well. Both automorphism orders divide the D5- multiple.
    for m,r in [(fac(11),1253376),(4*4**6*prod(4**j-1 for j in range(2,5)),12672)]:
        assert m*r==D
        val=uni(16,m)
        assert val>=uni(16,D)>T
        print('BW correction U16(2)',m,'quotient',r,'bound',val,flush=True)
    print('SU all-divisor tests',len(res),min(res),'original BW rows',len(extra),flush=True)
    # Compute the exact signed-cycle mean on a common denominator, without
    # rounding, and evaluate the tail by labelled cycle counts.
    tally=[];left=[]
    for n,q in [(j,2) for j in range(5,19)]+[(5,j) for j in (3,4,5)]:
        X=[(2*j*(q**j+b),q**j+b) for j in range(1,n+1) for b in (1,-1)]
        scale=lcm(*(t for t,x in X))
        Y=[(x,scale//t) for t,x in X]
        limit=(89*scale)//236
        ct=0
        for d in bounded_divs(lcm(*(x for x,k in Y)),gcd(2,q-1)*q**(2*n)):
            ct+=1;u=0
            for x,k in Y:
                u+=k*(x-gcd(x,d))
                if u>limit:break
            else:left.append((order_mass('S',n,q,d),n,q,d))
        tally.append(ct)
    left=[(1-v,n,q,d) for v,n,q,d in left]
    assert tally==[44,93,193,315,932,2207,5893,10276,16802,41187,84309,129767,200138,491478,283,573,1090]
    assert len(left)==23 and min(left)==(Q(1996,6851),6,2,3465)
    print('Sp exact means',sum(tally),'survivors',len(left),'weakest',min(left),flush=True)
    assert signature(5,'S')==Q(33497591,67232025)
    assert signature(6,'S')==Q(1911198494,3025441125)
    assert min(1-order_mass('S',n,2,fac(2*n+2)) for n in range(7,19))>Q(299,1000)
    for n in range(5,19):
        for b in sy.factorint(n):
            if b>2:
                assert 1-order_mass('S',n,2,b*prod(4**n-2**(i*b) for i in range(2*n//b)))>T
    for n,q,m in [(6,2,4*7800),(10,2,2*44352000),(11,2,495766656000),(17,2,2*20158709760),
                   (17,2,6*9196830720),(5,3,4*13685760)]:
        assert 1-order_mass('S',n,q,m)>Q(606,1000)
    # Minus rank four at q=3. Enumerate all order and spin combinations.
    x=Q(0)
    for p,w in signedtypes('-',4):
        r=[3**j-(-1)**b for j,b in p]
        for orders in product(*(div(s) for s in r)):
            if sum(s//d%2 for s,d in zip(r,orders))%2: continue
            if all(4%d for d in orders):x+=w*2*Q(prod(phi(d) for d in orders),prod(r))
    assert x==Q(241,820)
    print('Sp signatures, odd extension fields, BW and minus rank-four endpoint OK',x)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions must be enabled')
    counts()
    elementary()
    small_cases()
    classical_orders()
    geometry()
    fixed()
    binary()
    print('ALL INDEPENDENT CLASSICAL AND FUSION TESTS PASSED')

