"""Second verifier for all binary seeds. Only matrix decoding uses the producers.
The long polynomial field/large-prime tests are in independent_audit.py binary.
Substitutes ranks of sums of words for the primary-dimension gcd.
"""
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import itertools, json, math, os, random, sys, time
from pathlib import Path
from large_search import matrices as decode_s
from orthogonal_search import matrices as decode_o

if not __debug__: raise RuntimeError("enable assertions")
def bits(x):
    while x:
        i=x.bit_length()-1
        yield i
        x^=1<<i

def apply(A,x):
    y=0
    while x:
        i=x.bit_length()-1
        x^=1<<i
        y^=A[i]
    return y

def insert(E,x):
    while x:
        k=x&-x
        if k not in E:
            E[k]=x
            return True
        x^=E[k]
    return False

def rank(cols):
    E={}
    for x in cols:insert(E,x)
    return len(E)

def divmod2(x,y):
    q=0
    while x.bit_length()>=y.bit_length():
        j=x.bit_length()-y.bit_length()
        q|=1<<j
        x^=y<<j
    return q,x

@lru_cache(None)
def check_order(d,r):
    x=1
    for b in bin(r)[2:]:
        x=divmod2(sum(1<<(i*2) for i in bits(x))<<int(b),d)[1]
    assert x==1

def relation(A,v,space=None):
    # First dependence on a single cyclic vector (no quotient).
    piv={}
    j=0
    while True:
        if space is not None:insert(space,v)
        w=v
        a=1<<j
        while w:
            k=w&-w
            if k not in piv:break
            z,b=piv[k]
            w^=z
            a^=b
        if not w:return a
        piv[k]=w,a
        v=apply(A,v)
        j+=1

def q0(v,mask):
    return ((v>>1)&v&mask).bit_count()%2

@lru_cache(1024)
def certify(A,r):
    n=len(A)
    mask=((1<<n)-1)//3
    assert A!=tuple(1<<i for i in range(n))
    E={}
    for i,v in enumerate(A):
        assert 0<v<1<<n
        dual=((v&mask)<<1)|((v>>1)&mask)
        for j in range(i):
            assert (A[j]&dual).bit_count()%2==int(j==(i^1))
        if (1<<i) not in E:
            check_order(relation(A,1<<i,E),r)
    assert len(E)==n

def refinements(A,B,sign):
    n=len(A)
    mask=((1<<n)-1)//3
    E={}
    for M in (A,B):
        for j,v in enumerate(M):insert(E,v^(1<<j)^(q0(v,mask)<<n))
    if sign is None:
        assert 1<<n in E
    else:
        assert 1<<n not in E and len(E)==n
        x=1<<n
        for j in range(n-1,-1,-1):
            if (E[1<<j]&x).bit_count()%2:x+=1<<j
        assert q0(x,mask)==sign

def characteristic(M):
    # Lower Hessenberg reduction by simultaneous row and column operations.
    h=list(M)
    n=len(h)
    for i in range(n-1):
        k=i+1
        tail=h[i]>>k
        if not tail:continue
        if not tail&1:
            j=k+tail.bit_length()-1
            h[k],h[j]=h[j],h[k]
            u=(1<<j)|(1<<k)
            h=[v^u if ((v>>k)^(v>>j))&1 else v for v in h]
        add=(h[i]>>(k+1))<<(k+1)
        if add:
            h=[v^add if v>>k&1 else v for v in h]
            for j in bits(add):h[k]^=h[j]
        assert h[i]>>k==1
    minors=[1]
    for i,v in enumerate(h):
        t=minors[-1]<<1
        for j in range(i,-1,-1):
            if v>>j&1:t^=minors[j]
            if j==0 or not h[j-1]>>j&1:break
        minors.append(t)
    assert t&1 and t.bit_length()==n+1
    return t

def cyclic_seed(W,P):
    for j in range(len(W)):
        v=1<<j
        c=relation(W,v)
        d,t=divmod2(c,P)
        if t:continue
        x=0
        for b in bin(d)[2:]:
            x=apply(W,x)^(v if b=='1' else 0)
        assert x and relation(W,x)==P
        return x
    raise AssertionError("missing irreducible summand")

def verify(raw):
    row=json.loads(raw)
    case=tuple(row[:-5])
    seed,u,j,P,_=row[-5:]
    sign=case[1] if len(case)==6 else None
    A,B,r,s=(decode_o if sign is not None else decode_s)(case,seed)
    assert (r,s)==(case[-4],case[-2])
    n=len(A)
    e=P.bit_length()-1
    assert n==len(B)==2*case[0] and n//2<e<=n and 1<=j<=u<=8
    certify(A,r)
    certify(B,s)
    refinements(A,B,sign)
    bad={b:set() for b in (r,s) if n%b==0}
    W=B
    for i in range(1,u+1):
        W=tuple(apply(A,y) for y in W)
        if i==j:
            x=cyclic_seed(W,P)
            E={}
            insert(E,x)
            todo=[x]
            while todo and len(E)<n:
                v=todo.pop()
                for T in (A,B):
                    y=apply(T,v)
                    if insert(E,y):todo.append(y)
            assert len(E)==n
        if bad:
            d=characteristic(W)
            for b in list(bad):
                if any(t%b for t in bits(d)):
                    bad[b].add(i%b)
                    if b!=r or (b!=s and i%b) or len(bad[b])>1:del bad[b]
    assert not bad
    # A nontrivial commuting field divides every rank in the F2-algebra.
    g=math.gcd(e,n)
    rng=random.Random(seed)
    identity=tuple(1<<i for i in range(n))
    D=tuple(x^y for x,y in zip(W,identity))
    for step in range(256):
        g=math.gcd(g,rank(D))
        if g==1:return step
        # Change the sum, allowing either left or right multiplication.
        T=rng.choice((A,B))
        R=rng.choice((identity,A,B,W))
        if rng.randrange(2):D=tuple(apply(T,x)^y for x,y in zip(D,R))
        else:D=tuple(apply(D,x)^y for x,y in zip(T,R))
    raise AssertionError(('inconclusive rank test',raw))

if __name__=='__main__':
    t=time.perf_counter()
    rows=[]
    for label,expected in [('large',40411),('orthogonal',33036)]:
        data=Path(__file__).with_name(label+'.jsonl').read_text().splitlines()
        assert len(data)==expected
        rows.extend(data)
    start,end=map(int,sys.argv[1:]) if len(sys.argv)>1 else (0,len(rows))
    assert 0<=start<end<=len(rows)
    out=[]
    with ProcessPoolExecutor(min(2,os.cpu_count() or 1)) as pool:
        for i,v in enumerate(pool.map(verify,rows[start:end],chunksize=64),start+1):
            out.append(v)
            if i%5000==0:print(i,'elapsed',round(time.perf_counter()-t,1),flush=True)
    assert len(out)==end-start
    print('PASS binary matrix recheck',start,end,'tested',len(out),'max extra rank steps',max(out),'elapsed',round(time.perf_counter()-t,2))
