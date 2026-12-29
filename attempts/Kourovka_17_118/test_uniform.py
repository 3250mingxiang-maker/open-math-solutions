"""Independent modular regressions for the all-prime formula, including a
complete norm test at 5 and 7. Independent of the integer identity checker.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import json
from math import comb,factorial
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from verify_top import check

def block(m,p):
    d=json.loads(Path(__file__).with_name('base%d.json'%m).read_text(encoding='ascii'))
    assert d['m']==m
    L=Counter()
    for s,c in d['terms'].items():
        st=[];pairs=[]
        for j,h in enumerate(s):
            if h=='(':st.append(j)
            else:pairs.append((st.pop(),j))
        assert not st and len(pairs)==m
        for z in product(range(2),repeat=m):
            w=['']*(2*m)
            for b,(i,j) in zip(z,pairs):
                w[i]='xy'[b];w[j]='yx'[b]
            L[''.join(w)]+=c*(-1)**sum(z)
    sc=factorial(m)**2*pow(d['den'],-1,p)%p
    return {w:(c*sc)%p for w,c in L.items() if c%p}

def special(w):
    # The distinguished long subsequence has q+1 slots. Its first two
    # contribute det, and q-1 labelled singleton slots use the other letters.
    q=len(w)//2
    out=0
    for i,j in combinations(range(2*q),2):
        if w[i]==w[j]:continue
        # Unchosen labels can be matched to the tail iff their
        # colours are complementary, by total balance.
        a=w[j+1:].count('x');b=2*q-j-1-a
        for r in range(max(0,q-1-b),min(a,q-1)+1):
            s=q-1-r
            out+=(-1)**(r+(w[i]=='y'))*comb(a,r)*comb(b,s)*factorial(r)*factorial(s)
    return out

def test(p):
    q=p-1
    R=block(q,p)
    I=pow(factorial(q),-1,p)
    C={}
    for z in combinations(range(2*q),q):
        w=''.join('x' if j in z else 'y' for j in range(2*q))
        v=(special(w)-I*R.get(w,0))%p
        if v:C[w]=v
    print('direct formula, p',p,'support',len(C),flush=True)
    check(p,C)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    test(5);test(7)
