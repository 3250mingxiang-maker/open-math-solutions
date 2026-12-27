"""Round 2. Finite inequalities for the remaining irreducible classical cases."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from signed import *
from alternating import partitions
from signatures import signature
import re, tarfile
from atlas_scan import read_tables, ARCHIVE

@cache
def signed_partitions(n):
    if n==0:return {():F(1)}
    a=Counter()
    for j in range(1,n+1):
        for b in range(2):
            for s,v in signed_partitions(n-j).items():
                a[tuple(sorted(s+((j,b),)))]+=v/(2*n)
    assert sum(a.values())==1
    return a

def extension(t,n,b,kind):
    def eligible(e):
        if kind=='gl': return e%2==0
        if kind=='u': return e%4!=2
        if kind=='o': return e%4!=0
        assert kind=='odd' and b>2
        return e%b!=0 and (b-1)%e!=0
    ds=[e for e in degrees(n,t) if eligible(e)]
    # e=6 over the binary field uses order 9, success 2/3 instead of 6/7.
    binary=t in '+-' and n>=5
    def r(e): return 3 if binary and e==6 else firstprime(e)
    def rank(e):return e if e%2 else e//2
    long=[e for e in ds if rank(e)>n//2]
    v=sum(F(r(e)-1,2*rank(e)*r(e))*(2 if t in '+-' and rank(e)==n else 1)
          for e in long)
    if v>T:return v,False
    def fail(s):
        denom=1
        for e in ds:
            z=[j for j,neg in s if e in exps(j,neg)]
            if len(z)==1 and (z[0]//rank(e))%b:
                denom*=r(e)
        return F(1,denom)
    a={s:v*(2 if t in '+-' else 1) for s,v in signed_partitions(n).items()
       if t in 'SB' or sum(i[1] for i in s)%2==(t=='-')}
    assert sum(a.values())==1
    return 1-sum(w*fail(s) for s,w in a.items()),True

def geometry():
    rows=[]; extra=0
    for t,n in families():
        if n==2:continue
        D=dim(t,n)
        L=[e for e in degrees(n,t) if (e if e%2 else e//2)>n//2
           and not (n>=5 and t in '+-' and e==6)]
        v=miss(t,n,L)
        assert v>T,(t,n,v)
        rows.append((v,t,n,'blocks'))
        tests=[]
        if t!='B':
            # Overcheck even when the ambient type precludes a particular embedding.
            if (t,n)!=('+',4):
                tests.extend([(2,'u'),(2,'gl')])
            tests.append((2,'o'))
        else:
            tests.append((2,'gl')) # negative-cycle test for a quadratic subfield
        for b in primes(D-1):
            if b>2 and D%b==0 and (t,n)!=('S',3):tests.append((b,'odd'))
        for b,kind in tests:
            v,flag=extension(t,n,b,kind)
            assert v>T,(t,n,b,kind,v)
            extra+=flag
            rows.append((v,t,n,kind+str(b)))
    print('geometric and extension bounds',len(rows),'signed partition checks',extra,'min',min(rows))
    # PSp4 wreath, quadratic subfield, mixed signs in GL or U, restriction from q^2.
    assert F(1,5)+(1-F(4*7,7**2-1))/4>T
    assert F(1,5)+F(1,4)*(1-F(2,6))>T
    assert (F(1,2)*(1-(F(4,6)+F(4,8)+2*F(4,6*8))/4))>T
    assert (1-F(15,63)+1-F(1,13))/6>T # plus 8 over a square
    assert F(4,17)+F(1,4)*F(8,15)*F(3,5)>T
    assert orders('S',2,8,[60])>T
    assert (F(1,4)+F(3,8))*F(8,9)>T
    assert F(4*3**3+3**2-1,3**6-1)<F(15,63)
    for q in [5,7]:assert orders('S',3,q,[3*(q**3+i) for i in [-1,1]])>T
    assert (1-F(2,65)+1-F(48,63))/4>T
    for t in ['S','B']:
        for q in [4,5]:
            if cases(t,3,q):assert orders(t,3,q,[q*q+q+1,q*q-q+1,q*q-1])>T
    assert F(1,5)+(1-2*(F(1,6)+F(1,43)))/3>T
    for t,n,E in [('S',4,[4,8]),('+',4,[4,6]),('+',4,[3,4]),('-',4,[4,6,8]),
                  ('-',4,[3,4,8]),('B',3,[3,4]),('B',4,[3,6,8])]:
        assert miss(t,n,E)>T
    # q even orthogonal stabilizers in symplectic rank 2,3,4.
    assert (1-F(4,15)-F(1,2*15**2))/2>T

@cache
def primepart(m,e):
    # Upper bound for the part supported on primes congruent to 1 mod e.
    from symplectic import factors
    return prod(a for p,a in factors(m) if (p-1)%e==0)

def cutoff(t,n,M):
    # Every q at least u has the listed missing primitive parts.
    for u in [3,4,5,7,8,12,16,24,32,48,64,96,128,192,256,512,1024]:
        E=[e for e in degrees(n,t) if (u-1)**phi(e)>e*primepart(M,e)]
        if miss(t,n,E)>T:return u
    raise AssertionError((t,n,M))

def fixed():
    rows=[];tails=[]
    for t,n in families():
        D=dim(t,n)
        if n==2:continue
        casesM=[]
        if t!='S':
            casesM.append(('signed/deleted',2*lcm(*range(1,D+3))))
        if D&(D-1)==0:
            casesM.append(('extraspecial',2**(2*D)*prod(2**(2*i)-1 for i in range(1,D.bit_length()))))
        if t=='S':
            casesM+= [('J2',1209600),('L213',2184),('U33',24192),('A7',5040),('L27',672),('A5',240)] if n==3 else [('L217',4896),('A6',1440),('L27',672)]
        elif D<=12:
            casesM+={7:[('S62',1451520)],8:[('O8',2*174182400),('Sz',58240)] if t=='+' else [],
                     9:[('L217',2448),('L28',1512)],10:[('M22',887040),('L211',1320),('L34',40320)],
                     11:[('L33',11232)],12:[('L33',22464),('M12',380160),('L213',2184),('L211',1320)]}[D]
        for label,M in casesM:
            u=cutoff(t,n,M)
            tails.append((u,t,n,label))
            for q in range(2,u):
                if not is_prime_power(q) or not cases(t,n,q):continue
                if t=='B' and n==3 and q==3:continue # complete CTblLib labels
                if label=='M22' and q!=7:continue
                v=order(t,n,q,M)
                if label=='signed/deleted' and v<=T:
                    assert q==2 and (t,n) in [('-',5),('+',6),('-',6),('+',8)]
                    v=orders(t,n,q,[lcm(*p) for p in partitions(D+2)])
                    if v<=T:
                        assert (t,n)==('-',5)
                        v=signature(t,n,q)
                        print('deleted module signature',v)
                if label=='L213' and q==5 and n==3:
                    v=orders(t,n,q,[12,14,26])
                assert v>T,(t,n,q,label,v)
                rows.append((v,t,n,q,label))
    print('bounded exponents',len(tails),'largest cutoff',max(tails),'individual fields',len(rows),'min',min(rows))
    for ms in [[16,20,24],[8,10,12],[8,10,12,14]]:
        vs=[orders('S',2,q,ms) for q in range(7,32) if is_prime_power(q)]
        assert min(vs)>T and F(1,2)*(1-F(sum(ms),32**2-1))>T
        print('Sp4 fixed lists',ms,min(vs))

def gm(t,n,extra=None):
    def co(j,b):
        e=2*j
        # In the extra test e' <= n can coincide with a divisor of a long cycle.
        # A single event suffices on that cycle, use the stronger upper bound.
        v=F(1)
        if b and e>n:
            v=(F(3*e+1,(e+1)*(2*e+1)) if e+1 in primes(e+1) and 2*e+1 in primes(2*e+1)
               else F(1,e+1))
        if extra and extra in exps(j,b):
            v=min(v,F(1,firstprime(extra)))
        return (v,)
    return frac(n,t,co)

def bw():
    generic=[];supp=[]
    for t,n in families():
        if dim(t,n)<13: continue
        v=gm(t,n)
        if dim(t,n)==13:
            assert v==F(359,1287)>T
            print('GM dimension 13',v)
        if v>T:generic.append((v,t,n));continue
        assert t=='+' and n in (8,10,12)
        for e in range(3,n+1):
            u=gm(t,n,e)
            assert u>T,(t,n,e,u)
            supp.append((u,n,e))
        deg=sum(phi(d) for d in range(3,n+1))
        assert deg>2*n and 31**deg>2*32**(2*n)*prod(range(3,n+1))
        for q in range(3,32):
            if is_prime_power(q):
                assert prod(primitive(q,i) for i in range(3,n+1))>2*q**(2*n)
    print('GM generic minimum',min(generic),'extra degree minimum',min(supp))
    nodes=0;leaves=[]
    for t,n in families():
        if n<7 or t not in '+-':continue
        E=[d for d in degrees(n,t) if d!=6]
        def branch(i,c,m,new=False):
            nonlocal nodes
            nodes+=1
            if c>=4**n:return
            if new:
                v=miss(t,n,m)
                if v>T:
                    leaves.append((v,t,n,m));return
            assert i<len(E),(t,n,c,m)
            d=E[i]
            branch(i+1,c*primitive(2,d),m)
            branch(i+1,c,m+[d],True)
        branch(0,1,[])
    print('binary small S',nodes,'nodes',len(leaves),'probability leaves','min',min(leaves))
    cross=[('-',14,145926144000),('+',12,4157776806543360000),('+',11,42305421312000),
           ('+',11,2*898128000),('+',10,8*3265920),('-',7,2*4245696)]
    # Upper multiples of odd parts of automorphism orders, including diagram factors.
    L=lambda d,s:prod(2**i-s**i for i in range(2,d+1))
    C=lambda m,r=2:prod(r**(2*i)-1 for i in range(1,m+1))
    defining=[(n,6*L(d,s)) for d,n in [(4,7),(5,12),(6,17)] for s in [1,-1]]
    defining+=[(10,6*L(6,s)) for s in [1,-1]]
    defining+=[(18,4*C(3,4)),(7,2*C(3)),(13,2*C(4)),(8,2*C(4)),
               (16,4*(2**6-1)*C(5)),(13,2*prod(2**i-1 for i in [2,6,8,12]))]
    tab=[(order(t,n,2,M),t,n,M) for t,n,M in cross+[(t,n,M) for n,M in defining for t in '+-']]
    assert min(tab)[0]>T
    print('binary large BW order checks',len(tab),'min',min(tab))
    v=min(order('+',12,q,2*4157776806543360000) for q in [3,5])
    assert v>T
    print('odd Co1 minimum',v)
    v=orders('-',5,2,[gcd(lcm(*p),95040) for p in partitions(12)])
    assert v>T
    print('binary M12 overcheck',v)

def tables():
    _,c,f,m=read_tables()
    with tarfile.open(ARCHIVE) as arc:
        src=arc.extractfile(next(x for x in arc if x.name.endswith('/ctomax21.tbl'))).read().decode('latin1').replace('\\\n','')
    vec=re.search(r'ALF\("O7\(3\)M11","O7\(3\)",\s*\[([\d,\s]+)\]',src)[1]
    extra_map=('O7(3)M11','O7(3)',[int(x) for x in vec.split(',')])
    # The main parser must already have this map. Do not add it twice.
    assert f.count(extra_map)==1
    assert len(set(m['S6(2)']))==8
    assert [h for h,v in Counter(m['S6(3)']).items() if v>1]==['L2(13)']
    assert m['S6(3)'].count('L2(13)')==2
    assert len(m['F4(2)'])==14 and len(m['3D4(2)'])==9
    # No literal Maxes list is assumed here. Use the four specified fusions only.
    m['2E6(2)']=['O10-(2)','Fi22','2E6(2)M8','2E6(2)M9']
    for g in ['S4(4)','S4(5)','S6(2)','S6(3)','S8(2)','O7(3)','O8+(2)','O8-(2)','O8+(3)','G2(3)','G2(4)','G2(5)','3D4(2)','F4(2)','2E6(2)']:
        cc=c[g];vals={}
        for h,b,a in f:
            if b!=g or h not in m[g] or a.count(1)!=1:continue
            assert a[0]==1 and 1<=min(a) and max(a)<=len(cc)
            if h in c:
                assert len(a)==len(c[h]) and cc[0]%c[h][0]==0
                assert all(cc[j-1]%z==0 for j,z in zip(a,c[h]))
                fixed=Counter()
                for j,z in zip(a,c[h]):fixed[j]+=cc[j-1]//z
                assert sum(F(k,cc[j-1]) for j,k in fixed.items())==1
            v=sum(F(1,x) for i,x in enumerate(cc,1) if i not in a)
            assert v>T
            vals[h]=min(vals.get(h,1),v)
        assert set(vals)==set(m[g]),(g,set(m[g])-set(vals))
        print('fusions',g,len(m[g]),len(vals),min(vals.values()))
    assert orders('S',3,3,[12,14,26])==F(111,280)>T

if __name__=='__main__':
    assert __debug__
    geometry()
    fixed()
    bw()
    tables()

