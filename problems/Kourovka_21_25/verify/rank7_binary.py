"""Independent orbit lower bounds for all odd pairs in Omega_14^+-(2)."""
import json
import sys
from math import prod
from pathlib import Path
from random import Random
import numpy as np
from binary import ident, mpow, quad, symplectic
from explore import lower_bound
from orthogonal_search import targets, form_block, matrices, pullback, qform

def check(c,seeds):
    m,sign,r,k,s,h=c
    n=2*m
    a,ell=form_block(m,sign,r,k)
    assert quad(ell)==sign
    E=ident(n)
    order=2**(m*(m-1))*(2**m-(-1)**sign)*prod(4**i-1 for i in range(1,m))
    pts=np.array([x for x in range(1,1<<n) if qform(ell,x)==0])
    assert len(pts)==(2**m-(-1)**sign)*(2**(m-1)+(-1)**sign)
    idx=np.full(1<<n,-1)
    idx[pts]=np.arange(len(pts))
    def perm(U,p):
        assert U!=E and mpow(U,p)==E and symplectic(U) and pullback(U,ell)==ell
        val=np.zeros(1<<n,dtype=np.int64)
        for i,v in enumerate(U):
            val[1<<i:2<<i]=val[:1<<i]^v
        f=idx[val[pts]]
        assert np.array_equal(np.sort(f),np.arange(len(f)))
        return f
    A=perm(a,r)
    for trial,seed in seeds:
        u,b,rr,ss=matrices(c,seed)
        assert (u,rr,ss)==(a,r,s)
        result=lower_bound([A,perm(b,s)],order,-seed)
        if result:
            return [*c,trial,seed,result]
    raise AssertionError(c)

def main():
    assert __debug__ and sys.argv[1:] in (['search'],['verify'])
    data=Path('rank7_binary.jsonl')
    cases=list(targets(7,7))
    if sys.argv[1]=='search':
        rows=[]
        with data.open('w',encoding='utf8') as f:
            for c in cases:
                rng=Random(str(c))
                row=check(c,((i,rng.getrandbits(44)+1) for i in range(1,501)))
                print(json.dumps(row,separators=(',',':')),file=f,flush=True)
                rows.append(row)
    else:
        rows=[json.loads(s) for s in data.read_text().splitlines()]
        assert len(rows)==len(cases)
        for c,row in zip(cases,rows):
            assert row==json.loads(json.dumps(check(c,[row[6:8]])))
    print("Rank 7 binary orthogonal:",len(rows),"certificates,",
          sum(c[1]==0 for c in cases),"plus,",sum(c[1]==1 for c in cases),"minus,",
          sum(c[2]==c[4] for c in cases),"diagonal. Maximum trials",max(r[6] for r in rows))

if __name__=='__main__':
    main()
