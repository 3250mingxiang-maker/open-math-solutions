"""Optional scalar audit of every candidate discarded by the batch propagation.

Each candidate is independent. Run MiniSat's watched-literal propagation on
the original clauses with the nonzero words negated as assumptions. No group
joins, sample selection, bit masks or search by branching are used.
"""
if not __debug__:raise RuntimeError('assertions required')
from pathlib import Path
import lzma
from collections import defaultdict
from check_six import DD,F,structure
from pysat.solvers import Minisat22

def run():
    data=lzma.decompress(Path('characters6.xz').read_bytes()).decode('ascii').splitlines()
    retained=set(Path('characters6.txt').read_text(encoding='ascii').splitlines())
    assert len(data)==len(set(data))==164032 and len(retained)==7986 and retained<=set(data)
    batches=defaultdict(list)
    for line in data:
        if line in retained:continue
        i,p,x,y,d,w,z=map(int,line.split())
        batches[i].append((p,x,y,d,w,-z))
    assert set(batches)==set(DD)
    total=0
    for i in DD:
        formula,(A,B,C),_=structure(i,[],'twice')
        assert B[1:]+[A[2],C[2]]==[bytes([F+t]) for t in (1,2,3,4,-5)]
        coeffs=[]
        for n,word in formula.words.items():
            vector=[0]*5
            for token in word:
                k=token-F
                assert 1<=abs(k)<=5
                vector[abs(k)-1]+=1 if k>0 else -1
            if any(vector):coeffs.append((-n,*vector))
        with Minisat22(bootstrap_with=formula.rows) as solver:
            for p,x,y,d,w,z in batches[i]:
                assumptions=[neg for neg,a,b,c,e,f in coeffs if (a*x+b*y+c*d+e*w+f*z)%p]
                consistent,_=solver.propagate(assumptions=assumptions)
                assert not consistent,(i,p,x,y,d,w,z)
        print('PASS',i,len(batches[i]),'individual propagation conflicts',flush=True)
        total+=len(batches[i])
    assert total==156046
    print('PASS total',total,'individual propagation conflicts')
if __name__=='__main__':run()
