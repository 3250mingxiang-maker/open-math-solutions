"""Independent checks of the weighted determinant argument and exact certificates.

audit: enumerate the valid words from the shifted indices, expand the identities
directly on small examples, compare both permanent algorithms, check saved indices.
replay: recalculate matrices and determinants, ignoring the original random seeds.
portable: same certificate replay using ordinary subset DP in place of the GMP DLL
          (extremely slow for the larger jobs).
"""
from itertools import permutations
from math import factorial, gcd, prod
from pathlib import Path
from random import Random
from argparse import ArgumentParser
import json
from split_matrix import patterns, determinant, strip, one_row, permanents

HOME=Path(__file__).resolve().parent


def word_check(n):
    """Generate every admissible word with a depth-first search. No use of the formula."""
    m=n//2
    counts=[m,n%2,m]
    used=set()
    w=[]
    found=set()
    def visit():
        h=len(w)
        if h==n:
            v=tuple(j+z for j,z in enumerate(w))
            a=next((j for j,z in enumerate(w) if z!=0),n)
            E=tuple(j for j in range(n+2) if j!=a and j!=n+1-a)
            assert tuple(sorted(v))==E
            assert sum(x>y for i,y in enumerate(v) for x in v[:i])==m-a
            J=lambda z:tuple(i for i,x in enumerate(w) if x==z)
            found.add((a,J(2),J(0),J(1)[0] if n%2 else None))
            return
        for shift in range(3):
            if counts[shift] and h+shift not in used:
                counts[shift]-=1
                w.append(shift)
                used.add(h+shift)
                visit()
                used.remove(h+shift)
                w.pop()
                counts[shift]+=1
    visit()
    assert len(found)==len(patterns(n)) and found==set(patterns(n))
    return len(found)


def vand(xs):
    return prod(x-y for i,x in enumerate(xs) for y in xs[:i])


def explicit(n,rng):
    # Left side as a signed sum of actual Vandermonde products, no grouping.
    m=n//2
    a=rng.sample(range(1,3*n+1),n)
    b=rng.sample(range(1,3*n+1),n)
    shifts=[2]*m+[0]*m+[1]*(n%2)
    lhs=0
    for perm in permutations(range(n)):
        x=[a[i] for i in perm]
        inv=sum(t>y for i,y in enumerate(perm) for t in perm[:i])
        lhs+=(-1)**inv * prod(t**w for t,w in zip(x,shifts))*vand([u*v for u,v in zip(x,b)])
    row=one_row(b)
    rhs=0
    for h,c in enumerate(row):
        E=[j for j in range(n+2) if j not in (h,n+1-h)]
        d=determinant([[x**j for j in E] for x in a])
        if h==0:assert d==prod(a)*vand(a)
        rhs+=(-1)**(m-h)*d*c
    assert lhs==rhs


def direct_uniform(B):
    n=len(B)+1
    m=n//2
    pats=patterns(n)
    if n%2:
        P=permanents(B[:m],sorted({J for a,J,K,z in pats}))
        N=permanents(B[m:],sorted({K for a,J,K,z in pats}))
        return [P[J]*N[K] for a,J,K,z in pats]
    P=permanents(B[:m-1],sorted({J[:i]+J[i+1:] for a,J,K,z in pats for i in range(m)}))
    N=permanents(B[m-1:],sorted({K for a,J,K,z in pats}))
    return [P[J[:i]+J[i+1:]]*N[K] for a,J,K,z in pats for i in range(m)]


def collapse(V,n,t):
    m=n//2
    row=[0]*(m+1)
    i=0
    for a,J,K,z in patterns(n):
        for power in ([z] if n%2 else J):
            row[a]+=V[i]*t**power
            i+=1
    assert i==len(V)
    return row


def audit(lo,hi,uniform):
    from certify_split import gen_rows
    from uniform_split import rows,rows_even
    rng=Random(201002)
    words=sum(word_check(n) for n in range(2,max(hi,50)+1))
    print('exhaustive shifted-word check',2,max(hi,50),'valid words',words,flush=True)
    for n in range(3,9):explicit(n,rng)
    print('direct determinant sums for n=3..8 agree',flush=True)
    checks=0
    for n in range(4,18):
        for b,v in gen_rows(rng.sample(range(1,n+1),n)):
            assert v==one_row(b)
            checks+=1
        for b,v in (rows if n%2 else rows_even)(n,rng.sample(range(1,n),n-1)):
            assert v==direct_uniform(b)
            for t in (n,n+3):
                B=b+(t,) if n%2 else b[:n//2-1]+(t,)+b[n//2-1:]
                assert collapse(v,n,t)==one_row(B)
            checks+=1
    print('DP and batched signed sums agree on',checks,'rows, n=4..17',flush=True)
    for n in range(lo,hi+1):
        data=load(n,uniform)
        assert len(data['tests'])>=2
    print('PASS certificate structure',lo,hi,'uniform',uniform,flush=True)


def load(n,uniform):
    folder=HOME/('uniform_certificates' if uniform else 'split_certificates')
    data=json.loads((folder/f'{n}.json').read_text(encoding='utf8'))
    assert data['n']==n
    B=list(range(1,n+1-int(uniform)))
    m=n//2
    width=m+1 if not uniform else (len(patterns(n)) if n%2 else (m+1)*m)-1
    for b in data['orders']:
        assert sorted(b)==B
    for idx in data['tests']:
        assert len(idx)==len(set(idx))==width and all(0<=j<len(data['orders']) for j in idx)
    return data


def fast_rows(orders,n,uniform):
    from certify_split import gen_rows
    from uniform_split import rows,rows_even
    m=n//2
    step=m if uniform and n%2==0 else m+1
    make=(rows if n%2 else rows_even) if uniform else gen_rows
    assert len(orders)%step==0
    for start in range(0,len(orders),step):
        first=orders[start]
        if uniform and not n%2:
            B=[first[-1]]+first[:m-1]+first[m-1:-1]
        elif not uniform and n%2:
            B=first[:m]+[first[-1]]+first[m:-1]
        else:
            B=first
        for i,(b,v) in enumerate(make(n,B) if uniform else make(B)):
            assert list(b)==orders[start+i]
            yield v


def replay(n,uniform,portable):
    data=load(n,uniform)
    orders=data['orders']
    if portable:
        M=[(direct_uniform if uniform else one_row)(b) for b in orders]
    else:
        M=list(fast_rows(orders,n,uniform))
    assert len(M)==len(orders)
    if uniform:
        h=n//2 if n%2 else n-1
        assert h>1 and all(v[0]==factorial(n-1)*v[h] for v in M)
        assert all(collapse(v,n,2)[0] for v in M)
        M=[v[1:] for v in M]
    common=0
    for idx in data['tests']:
        assert len(idx)==len(M[0])
        common=gcd(common,determinant([M[j] for j in idx]))
    assert common
    rem=strip(common,n+1)
    # These prime powers only arise at the one-hole boundary p = n+2.
    if uniform and n in (21,27,29):
        assert rem=={21:23**5,27:29**6,29:31**7}[n]
        assert n+2 in (23,29,31)
    else:
        assert rem==1, (n,rem.bit_length())
    print('PASS replay',n,'uniform',uniform,'gcd stripped',rem,flush=True)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    ap=ArgumentParser()
    ap.add_argument('mode',choices=['audit','replay','portable'])
    ap.add_argument('lo',type=int)
    ap.add_argument('hi',type=int)
    ap.add_argument('--uniform',action='store_true')
    opt=ap.parse_args()
    if opt.mode=='audit':audit(opt.lo,opt.hi,opt.uniform)
    else:
        for k in range(opt.lo,opt.hi+1):replay(k,opt.uniform,opt.mode=='portable')


