"""Small B, C and D checks. No floating point or probabilistic arithmetic."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from pathlib import Path
import json
import numpy as np

from classical import param, data, actual, pairs, pt


def moment(h,planes,symp):
    # Binary coordinates, two bits per plane. Nonzero values 1,2,3
    # are permuted cyclically; this is linear over F_2.
    def quad(x):
        anis = sum(bool((x>>(2*j))%4) for j in range(planes))
        return (anis+(planes<h and x>>(2*planes)==3))%2

    def rotate(a,i):
        return 0 if a==0 else (a+i-1)%3+1

    maps = []
    for i in range(3):
        perm = [(j+i)%3 if j<3 else j for j in range(h)]
        for a in product(range(3),repeat=planes):
            if (i and sum(a[:3])%3) or (not i and not any(a)):
                continue
            g = 2+sum(bool(x) for x in a[3:]) if i else sum(bool(x) for x in a)
            maps.append((perm,a+(0,)*(h-planes),g))

    vectors = range(4**h)
    Q = np.array([quad(x) for x in vectors],dtype=np.int64)
    V = np.arange(4**h,dtype=np.int64)[:,None]
    A = np.array([[sum(rotate((x>>(2*perm[j]))&3,a[j])<<(2*j) for j in range(h))
                   for x in vectors] for perm,a,g in maps],dtype=np.int64)
    G = np.array([g for perm,a,g in maps],dtype=np.int64)
    # Y and Z are the tables of x(v), x^2(v), indexed by vectors, then maps.
    Y = A.T
    Z = A[np.arange(len(A))[:,None],A].T
    assert np.all(A[np.arange(len(A))[:,None],Z.T]==V.T)
    assert np.all(Q[Y]==Q[V])
    assert np.all(np.sum(Y==V,axis=0)==4**(h-G))
    assert len(maps)==len(set(row.tobytes() for row in A))
    T = Q[V]^Q[Y]^Q[V^Y]
    tag = 4*(V==Y)+2*(V==(Y^Z))+T
    # Each tag is below 8, so the base-5 histograms of four tags
    # fit in 10^6. Even 404^2 times the largest weight fits in int64.
    assert tag.min()>=0 and tag.max()<8 and 4*5**7<10**6
    den = 2**(1+h*(h-1+int(symp)))
    assert den*len(maps)**2 < 2**62

    def cost(code,weight):
        labels = np.unique(code,return_inverse=True)[1].reshape(-1)
        return int(np.bincount(labels)[labels]@weight)

    values = []
    for v in vectors[1:]:
        if any((v>>(2*j)&3)>1 for j in range(planes)) or (not symp and Q[v]):
            continue
        exponent = (h-G)*(h-G-1+int(symp))+G*(G-1)//2-T[v]*(G-1)
        assert exponent.min()>=0 and exponent.max()<20
        wt = 2**exponent
        key = G*8+tag[v]
        if symp:
            values.append(cost(key,wt))
            continue
        for w in vectors[1:]:
            if v^w<=w or Q[w] or Q[v^w]:
                continue
            i,j = tag[w],tag[w^v]
            key2 = key*64+np.minimum(i,j)+8*np.maximum(i,j)
            if h==4:
                values.append(cost(key2,wt))
                continue
            for t in vectors[1:]:
                orbit = [t,t^w,t^v,t^v^w]
                if t!=min(orbit) or any(Q[z] for z in orbit):
                    continue
                hist = np.sum(5**tag[orbit],axis=0)
                values.append(cost(key2*10**6+hist,wt))

    return [len(maps),len(values),max(values),den]


def b3_frames():
    """Orthonormal projective frames over F_3 and their binary partitions."""
    pts = np.array([x for x in product(range(3),repeat=7) if sum(y*y for y in x)%3==1
                    and next(y for y in x if y)==1],dtype=np.int32)
    assert len(pts)==351
    keys = 3**np.arange(7,dtype=np.int32)
    idx = np.full(3**7,-1,dtype=np.int32)
    for a in (1,-1):
        idx[((pts*a)%3)@keys] = np.arange(len(pts))
    p = []
    for perm in permutations(range(4)):
        if perm[0]//2!=perm[1]//2:
            continue
        for a,b in [(4,5),(5,4)]:
            for signs in product((1,-1),repeat=6):
                mat = pts[:,perm+(a,b,6)]*np.array(signs+(1,),dtype=np.int32)
                p.append(idx[(mat%3)@keys])
    assert len(p)==1024 and len({row.tobytes() for row in p})==1024
    p = np.array(p)
    assert np.all(np.sort(p,axis=1)==np.arange(len(pts)))

    neigh = [sum(1<<int(j) for j in np.flatnonzero(row==0)) for row in pts@pts.T%3]

    def frames(bag,line):
        if len(line)==7:
            yield line
            return
        while bag:
            i = (bag & -bag).bit_length()-1
            bag ^= 1<<i
            yield from frames(bag&neigh[i],line+(i,))

    def flag(f):
        # The first two pairs form a four-block. The last pair and
        # singleton are separate. Encode by nested tuples.
        pairs0 = sorted((tuple(sorted(f[:2])),tuple(sorted(f[2:4]))))
        return tuple(pairs0)+(tuple(sorted(f[4:6])),f[6])

    parts = sorted({flag(x) for x in permutations(range(7))})
    assert len(parts)==315

    @lru_cache(None)
    def fixed(perm):
        mark = []
        for z in parts:
            a = z[0]+z[1]+z[2]+(z[3],)
            mark.append(int(flag(tuple(perm[i] for i in a))==z))
        return np.array(mark,dtype=np.int32)

    hit = set()
    dist = Counter()
    lengths = Counter()
    total = 0
    for F0 in frames((1<<351)-1,()):
        total += 1
        if F0 in hit:
            continue
        rows = p[:,F0]
        labels = np.sort(rows,axis=1)
        orbit = set(tuple(i) for i in labels)
        assert hit.isdisjoint(orbit)
        hit.update(orbit)
        stab = rows[np.all(labels==F0,axis=1)]
        assert len(stab)*len(orbit)==1024
        lengths[len(orbit)]+=1
        sizes = sum(fixed(tuple(F0.index(i) for i in row)) for row in stab)
        for k,count in Counter(map(int,sizes)).items():
            assert k and count*k%len(stab)==0
            dist[k]+=count*k//len(stab)
    assert total==len(hit)==28431 and total*315*1024==9170703360
    assert sum(1024**2//k*c for k,c in dist.items())==9170703360
    return [total,sorted(lengths.items()),sorted(dist.items())]


def cost_at(fam,h,q,r,f,p):
    D,S,A,u,primes = param(fam,h,q,r,f)
    n,s,d = data(fam,h,q)
    assert p in primes and pt(A,p)==pt(D,p)
    iso = actual(n,q,s)
    a = list(pairs(fam,h,q,p))
    top = sum(z*z*m*C for m,z,C,c in a)
    side = sum(z*z*m*c for m,z,C,c in a)
    return F(top,(p-1)*iso),F(side,p-1)


def main():
    frames = b3_frames()
    assert frames[-1]==list(zip((2**j for j in range(11)),(6756,3142,1324,562,217,94,54,28,11,4,1)))
    print("B3 frames",frames)
    S = 4585351680
    bad = F(S*2-6756*1024**2,2)
    extra = S*sum(cost_at("B",3,3,3,1,p)[0] for p in [5,7,13])
    test = F(3*3**18)*(1-F(6*2**19,3**18))-bad-extra
    assert test>0
    print("B3 two-loss, odd losses and margin",bad,extra,test)
    ans = {"b3":frames,"margin":list(map(str,(bad,extra,test))),"moments":[]}
    for fam,h,b in (("C",4,4),("-",4,3),("-",5,5)):
        a = moment(h,b,fam=="C")
        D,S,A,u,primes = param(fam,h,2,2,1)
        assert a[3]==2*u
        other = sum(cost_at(fam,h,2,2,1,p)[1] for p in primes if p>3)
        left = u-F(a[2],2)-other
        assert left>6*max(pt(A,p) for p in primes)
        row = [fam,h,b,*a,str(other),str(left)]
        print("Flags over two",row)
        ans["moments"].append(row)
    for fam,h,good,mx in (("C",3,372,21),("+",4,2592,81)):
        D,S,A,u,primes = param(fam,h,2,2,1)
        extra = sum(cost_at(fam,h,2,2,1,p)[1] for p in primes if p>3)
        assert good-extra>6*max(mx,max(pt(A,p) for p in primes if p>3))
        print("Remaining prime losses",fam,h,extra)
    Path("classical_local.json").write_text(json.dumps(ans,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
