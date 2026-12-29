"""Independent check of the homogeneous norm certificates for p=5 and p=7.
Python >= 3.9 and NumPy. All arrays carry exact integers with explicit bounds.
The rank field in the search output is unnecessary for verification.
"""
from itertools import product
from math import factorial
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
import json
import numpy as np
from pathlib import Path


def check(p,coeff=None):
    assert p in (5,7)
    q = p-1
    if coeff is None:
        raw = json.loads(Path(__file__).with_name(f'norm{p}_top.json').read_text(encoding='ascii'))
        assert raw['p']==p
        coeff = raw['coefficients']
    assert coeff and all(w.count('x')==w.count('y')==q and len(w)==2*q
                         and type(c) is int and 0<c<p for w,c in coeff.items())
    # Words needed as matrix entries between all possible contexts, incl. prefixes.
    subs = sorted({w[a:b] for w in coeff for b in range(2*q+1) for a in range(b+1)},
                  key=lambda u:(len(u),u))
    pos = {t:i for i,t in enumerate(subs)}
    ctx = {}
    for t,c in coeff.items():
        for i in range(q+1):
            for j in range(q-i+1):
                ctx.setdefault((t[:i],t[2*q-j:]),[]).append((pos[t[i:2*q-j]],c))
    W = [''.join(w) for n in range(2*q+1) for w in product('xy',repeat=n)
         if w.count('x')<=q and w.count('y')<=q]
    # Propagate the coefficient of every substring. For each target t and
    # every terminal run of length k, the preceding prefix supplies 1/k! .
    # Work backwards by LENGTH so that all updates use the preceding state.
    # Before reduction the magnitude is at most q*(q*q)+q <= 222.
    actions=[]
    for a in 'xy':
        for k in range(1,q+1):
            dest = [i for i,t in enumerate(subs) if t.endswith(a*k)]
            src = [pos[subs[i][:-k]] for i in dest]
            actions.append((a,k,np.array(dest,dtype=np.int32),
                             np.array(src,dtype=np.int32),pow(factorial(k),-1,p)))
    # Batch the words across columns. Compute g^j for j=1,...,p-1 with
    # g = product exp(letter). The unit term j=0 does not affect |t|>=q.
    f = np.zeros((len(subs),len(W)),dtype=np.int16)
    f[0]=1
    N = np.zeros_like(f)
    masks = {(i,a):np.array([i<len(w) and w[i]==a for w in W],dtype=np.int16)
             for i in range(2*q) for a in 'xy'}
    for _ in range(q):
        for i in range(2*q):
            nxt = f.copy()
            for a,k,dest,src,c in actions:
                if len(dest):
                    nxt[dest] += (f[src]*masks[i,a])*c
            f = nxt % p
        N += f
    target = np.array([int('x' in w and 'y' in w) for w in W],dtype=np.int32)
    for (a,b),terms in ctx.items():
        row = np.zeros(len(W),dtype=np.int32)
        for idx,c in terms:
            row += c*N[idx]
        expected = 0 if a or b else target
        assert np.all((row-expected)%p==0), (p,a,b)
    print(f'PASS p={p}: {len(coeff)} coefficients, {len(subs)} substrings, '
          f'{len(W)} inputs x {len(ctx)} nontrivial contexts, index {p**(2*p-1)}')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check(5)
    check(7)
