"""Unitary-field bounds and actual two-slice homology assignments.
Exact arithmetic. The search uses no character values.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,prod
from random import Random
from check_unitary_matrices import HermitianField,coprime
from check_companions import pmul,divmod_poly
from check_unitary_labels import parts

stat=Counter()
rng=Random(19120505)

def constants():
    q=65536
    # Check the four decreasing sequences by their initial terms and ratios.
    def upper(x):  # exp(x) <= (1-x)^(-1)
        assert 0<=x<1
        return 1/(1-x)
    x=F(2,q-1)
    assert 3*x/2<1 and q*x*x<=F(5,q)
    assert F(1,q-1)+F(1,q*q-1)<=F(2,q)
    assert 1-F(5+128*(20+2),q)>=F(19,20)
    assert F(19,20)*F(127,128)>=F(9,10)
    assert upper(F(8,q))+2*q*F(4,q)**2<=1+F(48,q)
    assert 3*upper(F(4,q))<=128
    for s in (3,4):
        assert 4*s*s*upper(F(2*s,q))<=128
    assert F(25,9)*upper(F(4,q))/q<1
    assert 64*upper(F(4,q))<=128 and 6*upper(F(2,q))/q<1
    assert 4*upper(F(1,32))*(upper(F(1,32))-1)==F(128,961)
    assert 4/(1+F(q-32,128))<F(1,100)
    assert max(F(1,100),F(128,961))+F(128,q)<F(1,6)
    assert 65*48+128==3248 and F(6496,q)<F(1,10)
    assert 1-F(1,6)-F(1,10)>F(7,10)
    assert 2*F(7,10)*F(9,10)>1+F(176,q)
    print("Explicit constant comparisons at 65536 passed.")

def solve(q,cap):
    f=HermitianField(q)
    mul=f.M
    def power(x,n):
        r=1
        for i in range(n):r=mul[r][x]
        return r
    def det(p):return p[0] if len(p)%2 else f.N[p[0]]
    def quot(a,b):return mul[a][f.I[b]]
    pools=defaultdict(list)
    K={};mask={};factors={};prime_list=[]
    # Factor by admissible divisors of at most half the current degree.
    for l in range(1,cap+1):
        for p in f.polynomials(l):
            pools[l,det(p)].append(p)
            for j,v in enumerate(prime_list):
                if 2*(len(v)-1)>l:break
                c,r=divmod_poly(f,p,v)
                if not r:
                    factors[p]=(v,)+factors[c]
                    mask[p]=(1<<j)|mask[c]
                    break
            if p not in factors:
                factors[p]=(p,)
                mask[p]=1<<len(prime_list)
                prime_list.append(p)
            multi=Counter(factors[p])
            K[p]=gcd(q+1,*multi.values())
        for u in f.omega:assert len(pools[l,u])==q**(l-1)
        if l<2:continue
        # Exact inclusion-exclusion count in each prescribed slice.
        # The only correction to q^(l-1)*B comes from squarefree P of degree l.
        for u in f.omega:
            ban=defaultdict(int)
            for j,p in enumerate(pools[l,u]):
                for v in set(factors[p]):ban[v]|=1<<j
            for a in f.omega:
                for p in pools[l,a]:
                    forbidden=0
                    primes=set(factors[p])
                    for v in primes:forbidden|=ban[v]
                    b=q**(l-1)-forbidden.bit_count()
                    # q times the ideal answer is integral.
                    c=prod(q**(len(v)-1)-1 for v in primes)*q**(l-sum(len(v)-1 for v in primes))
                    if len(primes)==len(factors[p]): c+=(-1)**len(primes)*(q*(u==a)-1)
                    assert q*b==c
                    stat["determinant_counts"]+=1
        for _ in range(min(200,q**l)):
            p=rng.choice(pools[l,rng.choice(f.omega)])
            a=rng.choice(pools[l,rng.choice(f.omega)])
            assert (not (mask[p]&mask[a]))==coprime(f,p,a)
            stat["gcd_rechecks"]+=1
    @lru_cache(None)
    def stabilizers(p):
        d=len(p)-1
        return frozenset(z for z in f.omega if all(not a or power(z,d-j)==1 for j,a in enumerate(p)))
    def weight(C):
        e=gcd(q+1,*(K[p] for p in C))
        h=len(frozenset.intersection(*(stabilizers(p) for p in C)))
        assert all((len(p)-1)%(e*h)==0 for p in C)
        # The scalar translation exhibited in UU section 1 is an e-th power.
        return e*h
    @lru_cache(None)
    def labels(n,u):
        out={}
        # Positive successive quotient degrees on an ascending chain.
        def rec(ds,tail,det0):
            d=ds[0]
            base=tail[0] if tail else (1,)
            a=d-len(base)+1
            need=quot(u,det0)
            if a==0:
                pp=[base] if len(ds)>1 or det(base)==need else []
            else:
                choices=f.omega if len(ds)>1 else [quot(need,det(base))]
                pp=(pmul(f,base,v) for z in choices for v in pools[a,z])
            for p in pp:
                U=mul[det0][det(p)]
                C=(p,)+tail
                if len(ds)==1:
                    assert U==u and C not in out
                    out[C]=weight(C)
                else:rec(ds[1:],C,U)
        for shape in parts(n):rec(shape[::-1],(),1)
        return out
    def pair(n,beta,trial):
        dirs=[beta,f.I[beta]]
        table=[labels(n,1),labels(n,beta)]
        left,right=[dict(x) for x in table]
        assert sum(left.values())==sum(right.values())
        margins=[left,right]
        output=[]
        def record(i,C,Y,Q):
            margins[i][C]-=1;margins[1-i][Y]-=1
            output.append((i,C,Y,Q))
        for l in range(1,n):
            for i in (0,1):
                for C,w in margins[i].items():
                    if w==0 or len(C[0])-1!=l:continue
                    p,A,*tail=C
                    opp=margins[1-i]
                    cand=pools[l,mul[det(p)][dirs[i]]]
                    st=rng.randrange(len(cand)) if trial else 0
                    for k in range(len(cand)):
                        z=cand[(st+k)%len(cand)]
                        if mask[z]&mask[p]:continue
                        Y=(pmul(f,A,z),*tail)
                        while margins[i][C] and opp[Y]:record(i,C,Y,z)
                        if not margins[i][C]:break
                    if margins[i][C]:return False
        # Augment in the root graph on actual copies, using bit sets of
        # neighbors and an explicit alternating-path BFS on any stall.
        xx,yy=([C[0] for C,k in side.items() for j in range(k)] for side in margins)
        assert len(xx)==len(yy)
        ban=defaultdict(int)
        for j,y in enumerate(yy):
            for u in set(factors[y]):ban[u]|=1<<j
        allbits=(1<<len(yy))-1
        avail=allbits
        adj=[]
        for x in xx:
            b=allbits
            for u in set(factors[x]):b&=~ban[u]
            adj.append(b)
        mate=[-1]*len(yy)
        for i in range(len(xx)):
            a=adj[i]&avail
            if a:
                j=(a&-a).bit_length()-1
                mate[j]=i;avail^=1<<j
                continue
            prev={i:-1};fromx={};todo=[i];unseen=allbits
            end=-1
            for k in todo:
                z=adj[k]&unseen
                if z&avail:
                    j=((z&avail)&-(z&avail)).bit_length()-1
                    fromx[j]=k;end=j;break
                unseen^=z
                while z:
                    j=(z&-z).bit_length()-1;z^=1<<j
                    t=mate[j]
                    assert t>=0 and t not in prev
                    fromx[j]=k;prev[t]=j;todo.append(t)
            if end==-1:return False
            avail^=1<<end
            while end>=0:
                k=fromx[end];mate[end]=k;end=prev[k]
        assert avail==0 and sorted(mate)==list(range(len(xx)))
        for j,i in enumerate(mate):record(0,(xx[i],),(yy[j],),yy[j])
        # Replay every row by Euclidean gcd and polynomial multiplication,
        # independent of factor masks and matching order.
        check=[Counter(),Counter()]
        for i,C,Y,Q in output:
            assert C in table[i] and Y in table[1-i]
            assert len(C[0])==len(Q) and f.dual(Q)==Q and coprime(f,C[0],Q)
            assert det(Q)==mul[det(C[0])][dirs[i]]
            assert Y==((pmul(f,C[1],Q),)+C[2:] if len(C)>1 else (Q,))
            check[i][C]+=1;check[1-i][Y]+=1
        assert all(not any(m.values()) for m in margins)
        assert all(check[i]==table[i] for i in (0,1))
        stat['homology_rows']+=len(output)
        stat['homology_slices']+=1
        stat['nontrivial_weights']+=sum(v>1 for t in table for v in t.values())
        return True
    for n in range(4,cap+1):
        targets=sorted({power(c,n) for c in f.omega}-{1})
        failures=[]
        for beta in targets:
            if not any(pair(n,beta,k) for k in range(8)):failures.append(beta)
        print("q",q,"n",n,"successful ratios",len(targets)-len(failures),"of",len(targets),"unmatched",failures,flush=True)
        stat['unmatched_ratios']+=len(failures)
    labels.cache_clear();stabilizers.cache_clear()

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    constants()
    for q,n in ((2,10),(3,7),(4,6),(5,5),(7,5),(8,4),(9,4),(11,4)):
        solve(q,n)
    print(dict(stat))

