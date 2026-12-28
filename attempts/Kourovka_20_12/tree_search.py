"""Classification of the surviving adjacent (3,4) grids and the right anchors."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import permutations, product, combinations, combinations_with_replacement
from time import monotonic
import argparse

PAIRS = tuple(edge for i,j in combinations(range(3),2) for edge in ((i,j),(j,i)))


def inverse(word):
    return tuple(-x for x in reversed(word))


def reduce_word(word):
    stack = []
    for x in word:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    return tuple(stack)


def trees():
    """Generate all six-slot tables, taking the minimum under S3 x S4."""
    seen = set()
    for table in product(range(4), repeat=6):
        if table in seen or len(set(table)) < 4:
            continue
        index = dict(zip(PAIRS, table))
        if any(index[i,j] == index[j,i] for i,j in PAIRS):
            continue
        if any(index[i,j] == index[i,k] for i,j,k in permutations(range(3))):
            continue
        if len({frozenset((index[i,j],index[j,i])) for i,j in PAIRS}) != 3:
            continue
        orbit = {tuple(q[index[p[i],p[j]]] for i,j in PAIRS)
                 for p in permutations(range(3)) for q in permutations(range(4))}
        if table != min(orbit) or orbit & seen:
            raise ValueError("Orbit error")
        seen.update(orbit)
        yield table


def words(table):
    index = dict(zip(PAIRS, table))
    A = [(), (1,), (2,)]
    B = [(), None, None, None]
    for _ in range(3):
        for i,j in PAIRS:
            s,t = index[i,j],index[j,i]
            if B[s] is None and B[t] is not None:
                B[s] = reduce_word(inverse(A[i])+A[j]+B[t])
    if None in B or len(set(B)) != 4:
        raise ValueError("Invalid tree")
    for i,j in PAIRS:
        if reduce_word(A[i]+B[index[i,j]]) != reduce_word(A[j]+B[index[j,i]]):
            raise ValueError("Anchor mismatch")
    hist = Counter(reduce_word(a+b) for a in A for b in B)
    if Counter(hist.values()) != {1:6, 2:3}:
        raise ValueError("Unexpected multiplicities")
    free = [tuple(sorted(set(range(4)) - {index[i,j] for j in range(3) if i!=j}))
            for i in range(3)]
    if any(len(pair) != 2 for pair in free):
        raise ValueError("Column error")
    aa = [(0,index[0,i],i,index[i,0]) for i in (1,2)]
    return A,B,aa,free


def right_cases(table,r):
    A,B,aa,free = words(table)
    pairs = sorted(set(free))
    if r >= 4:
        # Oriented freely within each of two disjoint edges.
        for (i,j),(k,l) in combinations_with_replacement(pairs,2):
            C = [(),reduce_word(inverse(B[j])+B[i]),(3,),
                 reduce_word(inverse(B[l])+B[k]+(3,))]
            C += [(g,) for g in range(4,r)]
            yield 'matching', (A,B,C,aa,[(0,i,1,j),(2,k,3,l)]), None
    # With no disjoint edges the three edges of a triangle are all active.
    # Canonicalize all orientations using only permutations of the three C rows.
    oriented = sorted([(i,j) for e in pairs for i,j in permutations(e)])
    for triple in product(oriented, repeat=3):
        labels = dict(zip(combinations(range(3),2),triple))
        labels.update({(j,i):(l,k) for (i,j),(k,l) in list(labels.items())})
        if any(labels[i,j][0] == labels[i,k][0] for i,j,k in permutations(range(3))):
            continue
        if min(tuple(labels[p[i],p[j]] for i,j in combinations(range(3),2))
               for p in permutations(range(3))) != triple:
            continue
        (i,j),(k,l),(v,w) = triple
        C = [(),reduce_word(inverse(B[j])+B[i]),reduce_word(inverse(B[l])+B[k])]
        C += [(g,) for g in range(3,r)]
        yield 'triangle', (A,B,C,aa,[(0,i,1,j),(0,k,2,l)]), (v,w)


def run(r,log,start,stop):
    from avoid_search import Anchored, fast_refine, Solver
    tic = monotonic()
    cases = [(i,kind,data,last) for i,t in enumerate(trees())
             for kind,data,last in right_cases(t,r)]
    print('sizes',3,4,r,'cases',len(cases),'slice',start,stop,file=log)
    totals = [0,0,0,0]
    for k,(i,kind,data,last) in enumerate(cases):
        if k<start or (stop is not None and k>=stop):
            continue
        solver = Anchored()
        if last is not None:
            # The third edge exists and is critical. Add it before generating
            # any other clauses, so it is included in the word dictionary.
            A,B,C,_,_ = data
            v,w = last
            lab = B[v]+C[1]
            solver.add(solver.eq(lab,B[w]+C[2]))
            marks = []
            for a in A:
                ok = solver.pool.id()
                marks.append(ok)
                for x,b,c in product(A,B,C):
                    if x != a:
                        solver.add(-ok,-solver.eq(a+lab,x+b+c))
            solver.add(*marks)
        solver.setup(data)
        try:
            n = 0 if solver.solver.solve() is False else fast_refine(solver)
        except RuntimeError:
            print('UNRESOLVED',k,data,last,file=log)
            raise
        if solver.solver.get_status() is not False:
            raise ValueError("First SAT check failed")
        solver.solver.delete()
        with Solver(name='glucose4',bootstrap_with=solver.cnf) as second:
            if second.solve() is not False:
                raise ValueError("Second SAT check failed")
        print(k,i,kind,len(solver.cnf),n,solver.slow,'UNSAT x2',
              round(monotonic()-tic,2),file=log,flush=True)
        for a,b in enumerate((1,len(solver.cnf),n,solver.slow)):
            totals[a] += b
    if totals[0] == 0:
        raise ValueError("Empty slice")
    print('PASS',3,4,r,totals,'seconds',round(monotonic()-tic,2),file=log)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--log')
    p.add_argument('--right',type=int,default=5)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    args = p.parse_args()
    ts = list(trees())
    if len(ts)!=5:
        raise ValueError('Wrong number of trees')
    for i,t in enumerate(ts):
        print(i,t,words(t)[1],words(t)[3],Counter(a for a,_,_ in right_cases(t,args.right)))
    if args.log:
        if args.right < 5:
            raise ValueError("The search mode requires at least five right entries")
        with open(args.log,'w',encoding='utf-8',buffering=1) as f:
            run(args.right,f,args.start,args.stop)
    else:
        print('PASS. Five tree orbits. All free word identities verified.')
