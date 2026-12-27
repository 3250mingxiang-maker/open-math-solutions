"""Exact diagnostics for a three-prime family, including explicit witnesses.
No nonstandard packages. See solution.md for the group operations and proofs.
"""
from fractions import Fraction
from itertools import product
from math import comb
from collections import Counter
from random import Random
import json

if not __debug__:
    raise RuntimeError("Assertions required.")

def perm_tree(m):
    if m==1:
        return [(0,)]
    k=m//2
    h=perm_tree(k)
    return [u+tuple(x+k for x in v) for u,v in product(h,repeat=2)] + \
           [tuple(x+k for x in u)+v for u,v in product(h,repeat=2)]

def quotient_spectrum():
    # All signed permutations in W4 and all v in the normal 3^4.
    W=list(product(perm_tree(4),list(product((1,-1),repeat=4))))
    assert len(W)==128
    st=[]
    for v in product((0,1,-1),repeat=4):
        st.append(frozenset(j for j,(perm,signs) in enumerate(W)
                    if all(signs[i]*v[perm[i]]==v[i] for i in range(4))))
    minima={a for a in st if all(not b<a for b in st)}
    assert set(map(len,minima))=={4,8}
    core=set.intersection(*(set(a) for a in st))
    assert len(core)==1
    return dict(order=81*128,distinct_minima=dict(Counter(map(len,minima))),
                minimal_inputs=dict(Counter(len(x) for x in st if x in minima)))

# F_25 = F_5[w]/(w^2+w+1). Encode x + yw as x+5y.
def frob(t):
    x,y=t%5,t//5
    return (x-y)%5+5*((-y)%5)

def omega(t):
    x,y=t%5,t//5
    return (-y)%5+5*((x-y)%5)

def sub(x,y):
    return (x%5-y%5)%5+5*((x//5-y//5)%5)

def canonical(colors):
    if len(colors)==1:
        return colors[0],True
    h=len(colors)//2
    a,ok=canonical(colors[:h])
    b,ok2=canonical(colors[h:])
    return tuple(sorted((a,b))),ok and ok2 and a!=b

def choose_lists(lists):
    # Return representatives of three different free orbits.
    if len(lists)==1:
        return [[c] for c in lists[0][:3]]
    h=len(lists)//2
    result={}
    for a,b in product(choose_lists(lists[:h]),choose_lists(lists[h:])):
        key,free=canonical(a+b)
        if free:
            result[key]=a+b
    assert len(result)>=3
    return list(result.values())[:3]

def random_tree(n,rng):
    if n==1:
        return [0]
    a=random_tree(n//2,rng)
    b=[x+n//2 for x in random_tree(n//2,rng)]
    return a+b if rng.randrange(2)==0 else b+a

def sample(m,rng):
    # Normalize P2 = W_m^5. The Sylow 3 subgroup fixes center t.
    # The Sylow 5 generator modulo N is an affine signed block rotation.
    n=5*m
    t=[rng.randrange(25) for _ in range(n)]
    p=[]; signs=[]
    for j in range(5):
        p.extend(j*m+x for x in random_tree(m,rng))
        signs.extend(rng.choice((1,-1)) for _ in range(m))
    def twist(a):
        return [signs[i]*a[p[i]] for i in range(n)]
    def rotate(a):
        z=[0]*n
        for k in range(n):
            z[p[k]]=signs[k]*a[k]
        return twist(z[-m:]+z[:-m])
    a=[1]*n
    if a==rotate(a):
        a[0]=-1
    assert a!=rotate(a)
    # Translation by a does not normalize any affine lift with this linear part.
    v=[]
    for j in range(5):
        lists=[]
        for k in range(j*m,(j+1)*m):
            y=omega(t[k]) if a[k]==1 else omega(omega(t[k]))
            omit=sub(t[k],y)
            omit=omit if a[k]==1 else frob(omit)
            lists.append([c for c in range(25) if c!=omit])
        colors=choose_lists(lists)[rng.randrange(3)]
        for i,c in enumerate(colors):
            v.append(c if a[j*m+i]==1 else frob(c))
    for i in range(n):
        y=omega(t[i]) if a[i]==1 else omega(omega(t[i]))
        assert sub(t[i],y)!=v[i]
    for j in range(5):
        word=[v[k] if a[k]==1 else frob(v[k]) for k in range(j*m,(j+1)*m)]
        assert canonical(word)[1]
    return dict(t=t,block_permutation=p,block_signs=signs,a=a,v=v)

def experiment():
    for x in range(25):
        assert frob(frob(x))==omega(omega(omega(x)))==x
        assert frob(omega(x))==omega(omega(frob(x)))
    assert sum(frob(x)==x for x in range(25))==5
    assert sum(omega(x)==x for x in range(25))==1
    rng=Random(2126)
    report={'quotient':quotient_spectrum(),'family':[]}
    print(report['quotient'])
    m=1
    free_orbits=35
    list_count=24
    while m<=128:
        n=5*m
        T=2**(m-1)
        W=T*2**m
        order=5*(75**m*W)**5
        f2=Fraction(free_orbits*W,75**m)**5
        f3=Fraction(24,25)**n
        f5=1-Fraction(1,(3**m*W)**4)
        lower=Fraction(2**n-2**m,3**n)*Fraction(list_count,25**m)**5
        assert 0<lower<=min(f2,f3,f5)<1
        if m>=4:
            assert f2+f3<1
        runs=32
        for _ in range(runs):
            witness=sample(m,rng)
        if m==4:
            report['sample_m4']=witness
        report['family'].append(dict(m=m,order=str(order),two=str(f2),three=str(f3),
            five=str(f5),guaranteed_fraction=str(lower),samples=runs))
        print('m=%3d  order digits=%4d  success(2)=%.8g  success(3)=%.8g  lower=%.8g'%(
            m,len(str(order)),float(f2),float(f3),float(lower)))
        free_orbits=comb(free_orbits,2)
        list_count=list_count*(list_count-T)
        m*=2
    with open('wreath.json','w',encoding='utf8') as f:
        json.dump(report,f,indent=2)

if __name__=='__main__':
    experiment()
