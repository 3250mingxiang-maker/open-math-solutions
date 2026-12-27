"""Exact finite checks for the isolated-prime argument in families.md."""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import json
from sympy import primerange, divisors, isprime
from explore import load, order, fac
from simple_orders import simple_divisors, SPORADIC

# A positive index i denotes x^i-1. A negative index -i denotes x^i+1.
@dataclass(frozen=True)
class Row:
    name:str
    D:int
    nu:int
    indices:tuple
    central:int=1
    sign:int=1

    def z(self,q):
        return gcd(self.central,q-self.sign) if self.name[:1]!='D' else gcd(4,q**int(self.name[2:])-self.sign)

    def numerator(self,q):
        val=q**self.nu*prod(q**abs(i)-(1 if i>0 else -1) for i in self.indices)
        if self.name=='3D4': val*=q**8+q**4+1
        return val

    def size(self,q):
        z=self.z(q)
        n=self.numerator(q)
        assert n%z==0
        return n//z

    def poly(self,step):
        # Coefficients in increasing order after removing the characteristic part.
        c=[1]
        for i in self.indices:
            b=([(-1 if i>0 else 1)*v for v in c]+[0]*(abs(i)*step))
            for j,v in enumerate(c): b[j+abs(i)*step]+=v
            c=b
        if self.name=='3D4':
            b=c+[0]*(8*step)
            for j,v in enumerate(c):
                b[j+4*step]+=v
                b[j+8*step]+=v
            c=b
        return c


def rows():
    for n in range(2,10):
        yield Row('L'+str(n),n,n*(n-1)//2,tuple(range(2,n+1)),n)
    for n in range(3,18):
        yield Row('U'+str(n),2*(n-(n+1)%2),n*(n-1)//2,
                  tuple(i*(-1)**i for i in range(2,n+1)),n,-1)
    for n in range(2,9):
        yield Row('S'+str(2*n),2*n,n*n,tuple(range(2,2*n+1,2)),2)
    for n in range(4,10):
        for s in [1,-1]:
            if n==9 and s==1:continue
            yield Row('D'+('+' if s==1 else '-')+str(n),2*n-(2 if s==1 else 0),
                      n*(n-1),tuple(range(2,2*n,2))+(s*n,),4,s)
    yield Row('Sz',4,2,(-2,1))
    yield Row('R',6,3,(-3,1))
    yield Row('2F4',12,12,(-6,4,-3,1))
    yield Row('G2',6,6,(6,2))
    yield Row('3D4',12,12,(6,2))
    yield Row('F4',12,24,(2,6,8,12))
    yield Row('E6',12,36,(2,5,6,8,9,12),3)
    yield Row('2E6',18,36,(2,-5,6,8,-9,12),3,-1)
    yield Row('E7',18,63,(2,6,8,10,12,14,18),2)
    yield Row('E8',30,120,(2,8,12,14,18,20,24,30))


ALL={r.name:r for r in rows()}
TARGETS=('L3','U3','S4','Sz','R','G2','3D4','2F4','F4','E6','2E6','E7','E8')
LIMIT={s:2048 if s in ('E6','2E6') else (64 if s in ('E7','E8') else 1024) for s in TARGETS}


def eligible(name,p,f):
    q=p**f
    if name in ('Sz','R','2F4'):
        return p==(3 if name=='R' else 2) and f>=3 and f%2
    if name in ('G2','U3','S4','L2') and q==2:return False
    return not (name=='L2' and q==3)


def component(s,q):
    if s in ('L3','U3'):
        e=1 if s=='L3' else -1
        return (q*q+e*q+1)//gcd(3,q-e)
    if s=='S4':return (q*q+1)//gcd(2,q-1)
    if s=='Sz':return q*q+1
    if s=='R':return q*q-q+1
    if s=='G2':return q*q+(q if q%3==2 else -q)+1
    if s in ('3D4','2F4','F4'):return q**4-q*q+1
    if s in ('E6','2E6'):
        e=1 if s=='E6' else -1
        return (q**6+e*q**3+1)//gcd(3,q-e)
    if s=='E8':return cyclo(15,q)*cyclo(24,q)*cyclo(30,q)
    raise KeyError(s)


@lru_cache(None)
def cyclo(i,q):
    return (q**i-1)//prod(cyclo(int(d),q) for d in divisors(i) if d<i)


def factors(row,p,f):
    q=p**f
    counts=Counter({p:row.nu*f})
    for i in row.indices:
        for d in divisors(i if i>0 else -2*i):
            if i<0 and i%d==0:continue
            counts.update(fac(cyclo(int(d),q)))
    if row.name=='3D4':
        for d in (3,6,12):counts.update(fac(cyclo(d,q)))
    counts.subtract(fac(row.z(q)))
    assert all(e>=0 and isprime(r) for r,e in counts.items())
    assert prod(r**e for r,e in counts.items())==row.size(q)
    return +counts


def e7_check(q,p,F):
    # In E7 the order-7 and order-9 primitive primes can mix only with
    # their own block and (q-1)/gcd(2,q-1), and likewise with +1 for 14,18.
    blocks={}
    for i in (7,9,14,18):
        blocks[i]=[l for l in F if l!=p and l!=2 and q**i%l==1
                   and all(q**int(d)%l!=1 for d in divisors(i) if d!=i)]
        assert blocks[i]
    for r,v in F.items():
        barriers=[l for i,B in blocks.items() for l in B
                  if r not in B and ((q+(-1 if i in (7,9) else 1))//gcd(2,q-1))%r]
        assert r not in barriers
        M=prod(l**F[l] for l in barriers)
        assert all((r**a-1)%M for a in range(1,v)),(q,r,v,M)
        if r==2:assert barriers


def component_check(s,row,p,f,q):
    n,R=row.size(q),component(s,q)
    assert n%R==0 and gcd(R,n//R)==1 and R>1 and R%2
    F=factors(row,p,f)
    possible=[(r,a) for r,v in F.items() for a in range(1,v)
              if (r**a-1)%(R if R%r else n//R)==0]
    if possible:
        # Additional primes nonadjacent to the defining characteristic.
        other={'G2':(3,6),'F4':(8,12),'E6':(8,9,12),
               '2E6':(8,12,18),'E8':(15,20,24,30)}
        possible=[(r,a) for r,a in possible if r!=p or
                  all((p**a-1)%l==0 for l in F if l>2 and l!=p and
                      any(q**i%l==1 and all(q**int(d)%l!=1
                          for d in divisors(i) if d!=i) for i in other.get(s,())))]
    assert not possible,(s,q,possible)
    return F


def small(db,verified):
    counts=Counter()
    for s in TARGETS:
        row=ALL[s]
        for p in primerange(2,LIMIT[s]):
            q,f=p,1
            while q<LIMIT[s]:
                name=s+'('+str(q)+')'
                if name=='S4(3)':name='U4(2)'
                if eligible(s,p,f) and name not in verified:
                    n=row.size(q)
                    if s=='E7':
                        F=factors(row,p,f)
                        e7_check(q,p,F)
                    else:
                        F=component_check(s,row,p,f,q)
                    cand=[(g,n//m) for g,m,o in simple_divisors(n,db,F)
                          if m<n and not o%(n//m)]
                    assert not cand,(s,q,cand)
                    counts[s]+=1
                q*=p
                f+=1
        print('Finite fields below',LIMIT[s],s,counts[s],'additional targets',flush=True)
    return counts


def sporadic(db):
    total=0
    for t in SPORADIC+["2F4(2)'"]:
        m=order(db[t])
        for p,v in fac(2*m).items():
            for s in TARGETS:
                for f in range(1,v//ALL[s].nu+1):
                    q=p**f
                    if q>=LIMIT[s] and eligible(s,p,f):
                        total+=1
                        assert ALL[s].size(q) not in (m,2*m),(s,q,t)
    return total


def crosscheck_rows():
    # Independently compare the polynomial formulas to the simple-order generator.
    from simple_orders import lie_orders
    for p,f in [(2,3),(3,3),(5,1),(7,1),(11,1),(2,2)]:
        q=p**f
        data={name.split('(')[0]:(v,o) for name,v,o in lie_orders(p,f,140)}
        for t in ALL.values():
            if not eligible(t.name,p,f):continue
            label='O'+str(2*int(t.name[2:]))+t.name[1] if t.name.startswith('D') else t.name
            if label=='L2' and q in (4,5,7,9):continue
            v,o=data[label]
            assert t.size(q)==v and upper(t,q,f)%o==0,(label,q,v,o)
            c=t.poly(1)
            assert sum(x*q**i for i,x in enumerate(c))*q**t.nu==t.numerator(q)


def upper(row,q,f):
    # A multiple of |Out|, allowing graph factors even in characteristics
    # where the exceptional graph automorphism is absent.
    s=row.name
    if s in ['Sz','R','2F4','E8']:return f
    if s=='3D4':return 3*f
    if s=='D+4':return 6*row.z(q)*f
    return 2*row.z(q)*f


def same_char():
    # f=a*h and b=c*h with gcd(a,c)=1, x=p^h.
    # For x>65536 the congruence modulo x forces identical polynomials.
    assert 65536>3*34*30*16+17
    powers=[]
    for p in primerange(2,65537):
        x,h=p,1
        while x<=65536:
            if x<=3*34*30*h+17:powers.append((x,p,h))
            x*=p
            h+=1
    reps=0
    tests=0
    maxcoeff=0
    for s in TARGETS:
        S=ALL[s]
        for T in ALL.values():
            g=gcd(S.D,T.D)
            a,c=T.D//g,S.D//g
            gap=a*S.nu-c*T.nu
            if gap<0 or T==S:continue
            reps+=1
            if gap==0:
                A,B=S.poly(a),T.poly(c)
                assert A!=B,(s,T.name)
                if A[0]==B[0]:
                    A+=[0]*max(0,len(B)-len(A))
                    B+=[0]*max(0,len(A)-len(B))
                    first=next(abs(i-j) for i,j in zip(A,B) if i!=j)
                    maxcoeff=max(maxcoeff,first)
                    assert first<=17
            for x,p,h in powers:
                if x**a<LIMIT[s] or not eligible(s,p,a*h) or not eligible(T.name,p,c*h):continue
                q,u=x**a,x**c
                o=upper(T,u,c*h)
                assert o<=34*c*h
                if gap and x**gap>o:continue
                if not gap and x>S.z(q)*o+T.z(u) and x>17:continue
                tests+=1
                n,m=S.size(q),T.size(u)
                assert not (n>m and n%m==0 and o%(n//m)==0),(s,q,T.name,u)
    print('Same characteristic:',reps,'distinct type pairs,',tests,
          'integer comparisons, maximum first coefficient difference',maxcoeff)
    return dict(pairs=reps,comparisons=tests,coefficient=maxcoeff)


def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    db,_=load(28,32)
    verified=json.loads(Path('sieve.json').read_text('utf-8'))
    crosscheck_rows()
    result=dict(same=same_char(),sporadic=sporadic(db),small=small(db,verified))
    Path('families.json').write_text(json.dumps(result,indent=2),encoding='utf8')
    print('All isolated-component checks passed.',sum(result['small'].values()),'additional small fields.')


if __name__=='__main__':
    main()
