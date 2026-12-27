"""Cross-check binary certificate machinery by other algorithms.

One deterministic sample from each rank, plus every distinct basic block.
The full certificate replay is large_search.py verify large.jsonl.
"""
from collections import defaultdict
from functools import reduce
import json
from math import gcd
from random import Random
from sympy import Matrix, Poly, Symbol, isprime, factorint
from binary import block, charpoly, profile, large_factor
from large_search import matrices

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

X = Symbol('X')


def decode(columns):
    n = len(columns)
    return Matrix(n,n,lambda i,j: (columns[j]>>int(i))&1)


def bits(poly):
    return sum((int(c)%2)<<i for i,c in enumerate(reversed(poly.all_coeffs())))


def independent_powers(A,r):
    # Integer matrices over SymPy, reducing after every multiplication.
    n = A.rows
    D = Matrix.eye(n)
    for bit in bin(r)[2:]:
        D = (D*D)%2
        if bit=='1':
            D = (D*A)%2
    assert D == Matrix.eye(n) and A != D


def symp(A):
    n = A.rows
    J = Matrix(n,n,lambda i,j: int((int(i)^1)==j))
    assert (A.T*J*A)%2 == J


def check_common(A,B):
    # Independent GF(2) linear solve by RREF. The inconsistent system has
    # a pivot in the augmented column.
    n = A.rows
    equations = []
    for M in [A,B]:
        for i in range(n):
            v = list(map(int,M[:,i]))
            q = sum(a*b for a,b in zip(v[::2],v[1::2]))%2
            v[i] ^= 1
            equations.append(v+[q])
    r = 0
    for j in range(n):
        p = next((k for k in range(r,len(equations)) if equations[k][j]),None)
        if p is None:
            continue
        equations[r],equations[p] = equations[p],equations[r]
        for k in range(r+1,len(equations)):
            if equations[k][j]:
                equations[k] = [x^y for x,y in zip(equations[k],equations[r])]
        r += 1
    assert [0]*n+[1] in equations


def cross_check(w, orthogonal=False):
    if orthogonal:
        from orthogonal_search import form_block, matrices as orthogonal_matrices
        case, seed, u, j, P, _ = w[:6], *w[6:]
        A,B,r,s = orthogonal_matrices(case,seed)
        m,sign,r,k,s,l = case
        ell = form_block(m,sign,r,k)[1]
        # Signed sum of a binary quadratic form, computed as a product over
        # the hyperbolic planes. Also check each column with ordinary lists.
        values = [(ell>>i)&1 for i in range(2*m)]
        signed_sum = 1
        for a,b in zip(values[::2],values[1::2]):
            signed_sum *= sum((-1)**(x*y+a*x+b*y) for x in [0,1] for y in [0,1])
        assert signed_sum == (-1)**sign * (1<<m)
        for M in (A,B):
            for i,col in enumerate(M):
                v = [(col>>t)&1 for t in range(2*m)]
                value = sum(a*b for a,b in zip(v[::2],v[1::2]))
                value += sum(a*b for a,b in zip(v,values))
                assert value%2 == values[i]
    else:
        case, seed, u, j, P, _ = w[:5], *w[5:]
        A,B,r,s = matrices(case,seed)
    D,E = decode(A),decode(B)
    symp(D)
    symp(E)
    if not orthogonal:
        check_common(D,E)
    W = E
    for _ in range(j):
        W = (D*W)%2
    cols = tuple(sum(int(t)<<i for i,t in enumerate(W[:,c])) for c in range(W.rows))
    cp = Poly(W.charpoly(X).as_expr(),X,modulus=2)
    assert bits(cp) == charpoly(cols)
    # Use the low-level factor list to avoid ordering modular coefficients.
    fs = [(Poly.new(f,X),a) for f,a in cp.rep.factor_list()[1]]
    assert profile(bits(cp)) == (reduce(gcd,[f.degree()*a for f,a in fs]),P)
    big = next(f for f,a in fs if 2*f.degree()>W.rows)
    assert bits(big)==P
    # Test the order of the root by ordinary polynomial powering with SymPy.
    e = big.degree()
    def power(k):
        z = Poly(1,X,modulus=2)
        for b in bin(k)[2:]:
            z = (z*z).rem(big)
            if b=='1':
                z = (z*Poly(X,X,modulus=2)).rem(big)
        return z
    N = (1<<e)-1
    pp = 1
    for l in factorint(N):
        if all(pow(2,d,int(l))!=1 for d in range(1,e) if e%d==0):
            order = N
            while order%l==0 and power(order//l).is_one:
                order //= l
            while order%l==0:
                pp *= int(l)
                order //= l
    assert pp>2*e+1 and large_factor(P)


def main():
    by_rank, blocks = defaultdict(list), set()
    for line in open('large.jsonl'):
        w = json.loads(line)
        by_rank[w[0]].append(w)
        blocks.update([(w[2],w[1]),(w[4],w[3])])
    assert sorted(by_rank)==list(range(7,41))
    for k,r in sorted(blocks):
        H = decode(block(k,r))
        assert isprime(r)
        independent_powers(H,r)
        symp(H)
    print('Independently checked',len(blocks),'distinct blocks',flush=True)
    rng = Random(20261227)
    for m, rows in by_rank.items():
        ps = sorted(r for k,r in blocks if k<=m)
        assert [(w[1],w[3]) for w in rows] == [(r,s) for r in ps for s in ps if r<=s]
        assert set(ps) == set().union(*(set(factorint((1<<(2*i))-1)) for i in range(1,m+1)))
        cross_check(rng.choice(rows))
    print('Cross-checked prime coverage, and one word per rank for 34 ranks.')
    orth = defaultdict(list)
    for line in open('orthogonal.jsonl'):
        w = json.loads(line)
        orth[w[0],w[1]].append(w)
    assert sorted(orth) == [(m,d) for m in range(8,33) for d in (0,1)]
    for (m,d),rows in orth.items():
        ps = set(factorint((1<<m)-(-1)**d))
        ps.update(*[set(factorint((1<<(2*i))-1)) for i in range(1,m)])
        ps = sorted(ps)
        assert [(w[2],w[4]) for w in rows] == [(r,s) for r in ps for s in ps if r<=s]
        cross_check(rng.choice(rows),orthogonal=True)
    print('Cross-checked prime coverage and sampled forms and words in 50 orthogonal models.')


if __name__ == '__main__':
    main()
