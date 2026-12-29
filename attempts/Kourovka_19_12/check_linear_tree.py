"""Finite arithmetic and independent tests of the invariant-factor transport.
Enumerate actual polynomials with all coefficients over GF(q). No sampling.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd


def partition_check():
    p = [1]+[0]*47
    for j in range(2,48):
        for i in range(j,48):
            p[i] += p[i-j]
    assert all(i*p[i] <= 3**((i+1)//2) for i in range(2,48))
    assert (12*48)**2*3**48 < 4**48 and 3*49**2 < 4*48**2
    print("Partition estimate through 47, base and ratio at 48 verified")


def check_field(q, maxn):
    field = range(q)
    def plus(x,y):
        if q == 4: return x ^ y
        if q == 9: return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
        return (x+y)%q
    def times(x,y):
        if q == 4: return 1+(x+y-2)%3 if x and y else 0
        if q == 9:
            a,b,c,d=x%3,x//3,y%3,y//3
            return (a*c-b*d)%3+3*((a*d+b*c)%3)
        return x*y%q
    add = [[plus(a,b) for b in field] for a in field]
    mul = [[times(a,b) for b in field] for a in field]
    negative = next(i for i in field if add[1][i] == 0)
    for gen in range(1,q):
        a, logs = 1, {}
        while a not in logs:
            logs[a]=len(logs)
            a=mul[a][gen]
        if len(logs)==q-1: break
    assert len(logs)==q-1 and a==1
    one=(1,)
    polys=[[one]]+[
        [(a,)+t+(1,) for a in range(1,q) for t in product(field,repeat=d-1)]
        for d in range(1,maxn+1)]
    def pmul(x,y):
        if x==one: return y
        if y==one: return x
        out=[0]*(len(x)+len(y)-1)
        for i,a in enumerate(x):
            if a:
                row=mul[a]
                for j,b in enumerate(y):
                    out[i+j]=add[out[i+j]][row[b]]
        return tuple(out)
    # Sieve all monics with nonzero constant. Factors are stored with multiplicity.
    irr=defaultdict(list)
    fac={one:()}
    info={}
    for d in range(1,maxn+1):
        for i in range(1,d//2+1):
            for v in irr[i]:
                for u in polys[d-i]:
                    fac[pmul(v,u)] = (v,)+fac[u]
        for u in polys[d]:
            if u not in fac:
                irr[d].append(u)
                fac[u]=(u,)
            e=gcd(q-1,*Counter(fac[u]).values())
            h=gcd(q-1,*(j for j,c in enumerate(u) if c))
            det=(logs[u[0]]+d*logs[negative])%(q-1)
            info[u]=(e,h,det)
        K=Counter(info[p][2] for p in irr[d])
        assert len(K)==q-1
        assert min(K.values()) >= (1 if d==1 else (q-1)//2 if d==2 else q**(d-1)//d)
        if d>=3: assert d*min(K.values()) >= q**(d-1)
    assert len(fac)==q**maxn

    @cache
    def multiples(base,d):
        return tuple(pmul(base,z) for z in polys[d-len(base)+1])
    stats=Counter()
    for n in range(3,maxn+1):
        center=gcd(n,q-1)
        for beta in range(center,q-1,center):
            stats['slices']+=1
            def visit(R,b):
                # R is the tail, b is the degree of the leading invariant factor.
                stats['nodes']+=1
                base=R[0] if R else one
                r=len(base)-1
                assert b>=r
                degrees=[b]+[len(p)-1 for p in R]
                shift=sum(d*(d-1)//2 for d in degrees)
                tail_det=sum(info[p][2] for p in R)
                tail_split=gcd(center,*(info[p][0] for p in R))
                tail_stab=gcd(center,*(info[p][1] for p in R))
                tables=[{},{}]
                for p in multiples(base,b):
                    exp,stab,det=info[p]
                    D=(det+tail_det)%(q-1)
                    if D not in (0,beta): continue
                    e,h=gcd(tail_split,exp),gcd(tail_stab,stab)
                    w=h*gcd(e,(q-1)//h*shift)
                    assert all(d%(h*e)==0 for d in degrees)
                    assert 1<=w<=h*e
                    tables[int(D!=0)][p]=w
                    stats['labels']+=1
                    stats['weight_above_one']+=int(w>1)
                mass=[sum(t.values()) for t in tables]
                if b>r: assert mass[0]==mass[1],(q,n,beta,b,R,mass)
                else: assert min(mass)==0
                loads=[Counter(),Counter()]
                requests=[]
                for d in range(max(1,r),b//2+1):
                    for A in multiples(base,d):
                        excess=visit((A,)+R,b-d)
                        if not excess: continue
                        side=int(excess>0)
                        opts=[pmul(A,Q) for Q in irr[b-d]
                              if (tail_det+info[A][2]+info[Q][2])%(q-1)==(beta if side else 0)]
                        assert opts and len(set(opts))==len(opts)
                        assert all(opt in tables[side] for opt in opts)
                        loads[side].update(opts)
                        requests.append((side,abs(excess),opts))
                for side,amt,opts in requests:
                    # Split each candidate's first unit equally among requests using it.
                    assert all(loads[side][p] in (1,2) for p in opts)
                    assert sum(2//loads[side][p] for p in opts)>=2*amt,(q,n,beta,R,b,amt,opts)
                    stats['transfers']+=1
                    stats['mass_moved']+=amt
                    mass[side]-=amt
                assert min(mass)>=0
                if not R:
                    assert mass[0]==mass[1]
                return mass[0]-mass[1]
            assert visit((),n)==0
    print("q",q,"n through",maxn,dict(stats),flush=True)
    return stats


if __name__ == "__main__":
    if not __debug__: raise ValueError("Enable assertions")
    partition_check()
    total=Counter()
    for q,n in [(3,9),(4,7),(5,6),(7,5),(9,5),(11,4)]:
        total.update(check_field(q,n))
    print("Totals",dict(total))
