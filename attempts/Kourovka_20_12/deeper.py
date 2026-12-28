"""Additional two-pivot implications for the three disjoint (4,3,5) cases.

Each proposed implication is replayed by Python, using the original words.
The choice of which consequences to try can only affect runtime or completeness.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import os
os.environ['KOUROVKA_NATIVE'] = '1'
import argparse
from time import monotonic
from itertools import product
from avoid_search import Anchored, normalize, shapes, inverse, Solver
from small_triples import canonical
from word_oracle import lib, ct, encoded, fast_refine
from replay import pivot_image, check_batch


def conditional_clauses(v, focus):
    words, ids = zip(*v.base)
    initial = set(tuple(sorted(c)) for c in v.cnf if len(c) <= 3)
    old = set()
    for pivot in focus:
        if pivot == () or pivot not in v.rel:
            continue
        i = v.rel[pivot]
        if (-i,) in initial or not any(pivot.count(x)+pivot.count(-x)==1 for x in pivot):
            continue
        byimage = {}
        for j,w in enumerate(words):
            if w == pivot:
                continue
            byimage.setdefault(pivot_image(pivot,w), j)
        if next(iter(byimage)) != ():
            raise ValueError('identity index')
        image = tuple(byimage)
        source = tuple(byimage.values())
        packed = encoded(image)
        cap = len(source)*48
        while True:
            out=(ct.c_int*(3*cap))()
            n=lib.implications(len(source),packed,cap,out)
            if n<=cap:
                break
            cap=n
        for j in range(0,3*n,3):
            a,b,c=source[-out[j]], source[-out[j+1]], source[out[j+2]]
            premises = [a] + ([b] if b else [])
            clause = tuple(sorted([ids[c]]+[-ids[u] for u in premises]))
            if clause in initial or any((-ids[u],) in initial for u in premises):
                continue
            full = tuple(sorted((-i,)+clause))
            if full in old or full in initial:
                continue
            check_batch([pivot] + [words[u] for u in premises], words[c])
            old.add(full)
            v.add(*full)
    return len(old)


def run(k, record=None):
    tic=monotonic()
    size=(4,3,5)
    a,b=list(shapes(*size))[k]
    data=normalize(*size,a,b)
    A,B,C,aa,cc=data
    v=Anchored()
    v.setup(data)
    print('index',k,'anchors',a,b,'base',len(v.base),'clauses',len(v.cnf),flush=True)
    # Choose one cell in column 4 and one in row 2. Include every
    # possible comparison with a different last (or first) coordinate.
    # The branch is never required to satisfy a chosen pivot.
    def attempts(point, pool):
        return sorted(set(canonical(point+inverse(p)) for p in pool),key=lambda p:(len(p),p))
    focuses = [
        attempts(A[0]+B[1]+C[4], (x+y+z for x,y,z in product(A,B,C[:4]))),
        attempts(A[2]+B[1]+C[0], (x+y+z for x,y,z in product(A[:2],B,C))),
    ]
    done=set()
    for j,f in enumerate(focuses):
        n=conditional_clauses(v,[p for p in f if p not in done])
        done.update(f)
        print('stage',j,'pivots',len(f),'new clauses',n,'seconds',round(monotonic()-tic,2),flush=True)
        if not v.solver.solve():
            break
    try:
        steps = fast_refine(v)
    except RuntimeError as e:
        print('UNRESOLVED',k,e,len(v.cnf),v.slow,flush=True)
        raise
    if v.solver.get_status() is not False:
        raise ValueError("First solver did not certify UNSAT")
    v.solver.delete()
    print('CaDiCaL UNSAT',k,len(v.cnf),steps,v.slow,round(monotonic()-tic,2),flush=True)
    with Solver(name='glucose4',bootstrap_with=v.cnf) as other:
        if other.solve() is not False:
            raise ValueError("Second SAT check failed")
    if record is not None:
        record(k, v.pool.top, v.cnf)
    print('PASS',k,len(v.cnf),steps,v.slow,'UNSAT x2',round(monotonic()-tic,2),flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('index',type=int,choices=[71,72,85])
    args=p.parse_args()
    run(args.index)
