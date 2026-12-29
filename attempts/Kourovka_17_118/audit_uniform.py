"""Integer proof of the two finite identities used in the all-prime construction.
This file needs only Python's standard library and base4.json, base6.json.
No generator, saved matrix, CAS, or auxiliary rank is used.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from collections import Counter
from math import factorial, comb, prod
from pathlib import Path
import json

def binary(m):
    for h in combinations(range(2*m),m):
        yield ''.join('x' if i in h else 'y' for i in range(2*m))

def arcs(s,m):
    assert len(s)==2*m and set(s)=={'(',')'}
    a=[]; stack=[]
    for i,c in enumerate(s):
        if c=='(':stack.append(i)
        else:a.append((stack.pop(),i))
    assert not stack and len(a)==m
    return a

def read(m):
    data=json.loads(Path(__file__).with_name('base%d.json'%m).read_text(encoding='ascii'))
    assert data['m']==m and data['den']=={4:6,6:5760}[m]
    D=data['den'];T=data['terms']
    assert all(type(v) is int and v!=0 for v in T.values())
    A=[(arcs(s,m),c) for s,c in T.items()]
    # Evaluate the determinant on each word, independent of any orientation enumeration.
    E={'xy':1,'yx':-1,'xx':0,'yy':0}
    lam={w:sum(c*prod(E[w[i]+w[j]] for i,j in a) for a,c in A) for w in binary(m)}
    assert len(lam)==comb(2*m,m) and lam['x'*m+'y'*m]==D
    return D,lam,len(T)

def weak(n,m):
    if m==1:
        yield (n,)
        return
    for a in range(n+1):
        for tail in weak(n-a,m-1):yield (a,)+tail

def main(m):
    D,lam,nd=read(m)
    r=Counter()
    ntuples=contrib=0
    for s in range(m+1):
        for I in weak(m-s,m):
            ntuples+=1
            out=0
            for j in product(*(range(i+1) for i in I)):
                # One term of (ad_y)^i x for each factor, plus the right context.
                w=''.join('y'*(i-a)+'x'+'y'*a for i,a in zip(I,j))+'y'*s
                c=(-1)**sum(j)*prod(comb(i,a) for i,a in zip(I,j))
                out+=c*lam[w]
                contrib+=1
            r[s,tuple(sorted(I))]+=out
    assert len(r)=={4:12,6:30}[m]
    assert ntuples==comb(2*m,m)
    assert {k:v for k,v in r.items() if v}=={(m,(0,)*m):D}
    print('m',m,'denominator',D,'diagrams',nd,'balanced words',len(lam),'support',sum(bool(v) for v in lam.values()))
    print(' bracket expansion summands',contrib,'ordered tuples',ntuples,'monomials',len(r),'only nonzero',[(k,v) for k,v in r.items() if v])
    # Extra independent check of the low degree on powers of exp(x)exp(y).
    # A positive block of such a product has the form x^a y^b.
    @cache
    def blocks(w):
        if not w:return (F(1),)
        t=[F(0)]*(len(w)+1)
        for i in range(1,len(w)+1):
            if 'yx' in w[:i]:break
            a=w[:i].count('x')
            for j,c in enumerate(blocks(w[i:])):
                t[j+1]+=c/F(factorial(a)*factorial(i-a))
        return tuple(t)
    C=[sum(lam[w]*blocks(w)[i] for w in lam)*F(factorial(m)**2,D) for i in range(2*m+1)]
    assert not C[0] and not any(C[m:])
    print(' normalized nonzero binomial coefficients on powers',[(j,str(c)) for j,c in enumerate(C) if c])
    print('PASS')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main(4);main(6)
