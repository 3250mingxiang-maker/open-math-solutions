"""Exact checks of the central-coordinate extraction in solution.md.
Uses honest power maps of triangular groups, and separate stress tests with
arbitrary scalar-homogeneous tables. These latter tables need not be realizable.
"""
from itertools import product
from math import prod
from collections import Counter
from random import Random

def coefficient(row, j, p):
    # Lagrange polynomial through all p points. For j>0 the coefficient is
    # minus the sum of a^(p-1-j) f(a), with 0^0=1. The constant term is f(0).
    if j == 0:
        return row[0]
    return -sum(pow(a, p-1-j, p)*y for a,y in enumerate(row)) % p

def extract(table, p):
    dims = len(next(iter(table)))
    assert len(table) == p**dims
    count = sum(y != 0 for y in table.values())
    assert count > 0 and not table[(0,)*dims]
    powers = []
    f = table
    for n in range(dims,0,-1):
        rows = {u: [f[(a,)+u] for a in range(p)] for u in product(range(p),repeat=n-1)}
        for j in range(p-1,-1,-1):
            g = {u:coefficient(row,j,p) for u,row in rows.items()}
            if any(g.values()):
                break
        else:
            raise AssertionError('Zero function during extraction')
        # Check the specific pullback formula for every fibre, every starting
        # point, and every value of the new variable. Central multiplication
        # translates the first coordinate. Powers accumulated earlier are
        # independent variables and factor out of this one-dimensional test.
        for u,row in rows.items():
            if g[u]:
                assert sum(x != 0 for x in row) >= p-j
            for b in range(p):
                for v in range(p):
                    samples = [row[(b+a*v)%p] for a in range(p)]
                    assert coefficient(samples,j,p) == g[u]*pow(v,j,p)%p
        powers.append(j)
        f = g
    D = sum(powers)
    assert f[()] and D > 0 and (D-1)%(p-1)==0
    k = (D-1)//(p-1)
    assert count >= prod(p-j for j in powers) >= (p-1)*p**(dims-1-k)
    return tuple(powers),count

def unitriangular(n,p):
    # Rows are indexed by distance from the diagonal, longest first.
    # Killing the first surviving coordinate quotients by a central subgroup.
    pairs = [(i,i+k) for k in range(n-1,0,-1) for i in range(n-k)]
    index = {a:k for k,a in enumerate(pairs)}
    def mul(x,y):
        return tuple((x[r]+y[r]+sum(x[index[i,t]]*y[index[t,j]]
                                     for t in range(i+1,j)))%p
                      for r,(i,j) in enumerate(pairs))
    zero=(0,)*len(pairs)
    f = {}
    for x in product(range(p),repeat=len(pairs)):
        y = zero
        for _ in range(p):
            y = mul(y,x)
        assert not any(y[1:])
        assert f.setdefault(x[1:],y[0])==y[0]
        for i in range(len(x)):
            z = tuple(int(k==i) for k in range(len(x)))
            assert mul(z,x)[i:] == mul(x,z)[i:] == ((x[i]+1)%p,)+x[i+1:]
    exps,count = extract(f,p)
    assert exps == (0,)*(len(pairs)-1-p)+(1,)*p
    print(f'UT({n},{p}): all {p**len(pairs)} group elements, '
          f'{count*p} bad, extracted exponents {exps}')

def heisenberg(p):
    # Coordinates (central, x, y) on UT(3,p) with central entry z + xy/2.
    # In these coordinates scalar powering is ordinary scalar multiplication.
    rng=Random(p)
    pts=list(product(range(p),repeat=3))
    h=pow(2,-1,p)
    def mul(u,v):
        a,x,y=u
        b,s,t=v
        return ((a+b+(x*t-y*s)*h)%p,(x+s)%p,(y+t)%p)
    def smul(t,v):
        return tuple(t*a%p for a in v)
    lines={}
    for v in pts[1:]:
        t=next(x for x in v if x)
        lines[v]=(smul(pow(t,-1,p),v),t)
        a=(0,0,0)
        for t in range(p):
            assert a==smul(t,v)
            a=mul(a,v)
        assert a==(0,0,0)
    basis=sorted({a for a,t in lines.values()})
    values=Counter()
    for trial in range(len(basis)+24):
        c = {a:(int(i==trial) if trial<len(basis) else rng.randrange(p))
             for i,a in enumerate(basis)}
        table={(0,0,0):0,**{v:t*c[a]%p for v,(a,t) in lines.items()}}
        e,count=extract(table,p)
        values[sum(e)]+=1
        if trial<len(basis):
            assert count==p-1 and sum(e)==2*p-1
    print(f'UT(3,{p}) scalar-homogeneous stress tests: {sum(values.values())} tables, '
          f'degree distribution {dict(values)}')

def extremal(p,k):
    f = {v:(v[0] if not any(v[1:]) else 0) for v in product(range(p),repeat=k+1)}
    e,count = extract(f,p)
    assert e == (1,)+(p-1,)*k and count==p-1
    print(f'Line support p={p}, k={k}: bad {count}/{len(f)}, degree {sum(e)}')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    unitriangular(3,2)
    unitriangular(4,3)
    for p in (3,5,7):
        heisenberg(p)
    for p,k in [(2,1),(3,1),(5,2),(7,2)]:
        extremal(p,k)
