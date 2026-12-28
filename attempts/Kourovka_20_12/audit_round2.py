"""Independent finite checks of the size-11 orbit cover and the two runs' logs.

The SAT solvers are exercised by avoid_search.py itself. This script checks
index coverage, candidate selection, and recorded counts, not SAT proofs.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import combinations, permutations, product
from pathlib import Path
import os
import re

os.environ['KOUROVKA_NATIVE'] = '0'
from avoid_search import shapes, normalize
from tree_search import reduce_word, trees, words

HERE = Path(__file__).resolve().parent
EXPECTED = {(4,3,4): (50,316090,1021,27),
            (3,4,4): (264,1672307,222,53),
            (3,5,3): (199,1435452,283,87)}


def require(p):
    if not p:
        raise ValueError("Audit failure")


def all_pairs(n,m):
    # Unordered anchors. Generate from all ordered four-index strings,
    # only identifying exchange of the two edges and changes of orientation
    # of disjoint edges. No reduction of middle names at this step.
    cases = set()
    for i,j,k,l in product(range(m),repeat=4):
        if i==j or k==l:
            continue
        if (i,j)!=(k,l):
            cases.add((0, *sorted([(i,j),(k,l)])))
        if n>=4:
            cases.add((1, *sorted([tuple(sorted((i,j))),tuple(sorted((k,l)))])))
    return cases


def check_selection(n):
    subs = [set(t) for k in range(2,n+1) for t in combinations(range(n),k)]
    tested = 0
    for first, other in product(subs,repeat=2):
        for ed in combinations(first,2):
            edge = set(ed)
            if len(first)>len(other) or edge<=other:
                continue
            tested += 1
            # Every point of other shares an edge direction different
            # from the chosen one, by the preceding directional step.
            require(any(edge-e and e-edge and (edge-e).isdisjoint(other)
                        and (e-edge).isdisjoint(first)
                        for e in map(set,combinations(other,2))))
    return tested


def move(anchor,perm):
    d,u,v=anchor
    labels=[]
    for pair in (u,v):
        p=tuple(perm[x] for x in pair)
        labels.append(tuple(sorted(p)) if d else p)
    return (d,*sorted(labels))


def orbit_check(size):
    l,m,r=size
    expected=set(product(all_pairs(l,m),all_pairs(r,m)))
    seen=set()
    reps=list(shapes(*size))
    require(len(reps)==EXPECTED[size][0])
    for a,b in reps:
        orbit={(move(a,q),move(b,q)) for q in permutations(range(m))}
        if l==r:
            orbit |= {(y,x) for x,y in orbit}
        require(not (orbit & seen))
        seen |= orbit
        A,B,C,aa,cc=normalize(*size,a,b)
        require((len(A),len(B),len(C))==size and not any((A[0],B[0],C[0])))
        for i,j,k,t in aa:
            require(reduce_word(A[i]+B[j])==reduce_word(A[k]+B[t]))
        for i,j,k,t in cc:
            require(reduce_word(B[j]+C[i])==reduce_word(B[t]+C[k]))
    require(seen==expected)
    return len(seen)


def check_log(name,size):
    lines=(HERE/name).read_text(encoding='utf-8-sig').splitlines()
    count=EXPECTED[size][0]
    require(lines[0]==f'sizes {size} normalized shapes {count} slice 0 None')
    require(len(lines)==count+3)
    vals=[]
    for k,line in enumerate(lines[2:-1]):
        row=line.split()
        require(len(row)==8 and int(row[0])==k and row[5:7]==['UNSAT','x2'])
        vals.append(tuple(map(int,row[:5])))
    actual=(count,)+tuple(sum(r[i] for r in vals) for i in (2,3,4))
    require(actual==EXPECTED[size])
    require(lines[-1].startswith(f'PASS {size} cases, clauses, refinements, slow {list(actual)} seconds '))
    return vals


def check_lean():
    log=HERE/'round2-lean-check.txt'
    raw=log.read_bytes()
    s=raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig')
    lines=[line.strip() for line in s.splitlines() if line.strip()]
    require(len(lines)==26)
    for line in lines:
        require(line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]'))
    for lemma in ('escape_predecessors','avoid_row_pad','avoid_row_right','three_three_any','three_implies_strong'):
        require(any('.'+lemma+"'" in line for line in lines))
    base=(HERE/'partial.lean').read_text(encoding='utf-8-sig')
    orig=(HERE/'original.lean').read_text(encoding='utf-8-sig')
    def definition(s):
        return s[s.index('def HasUniqueNProd'):].split('\n\n')[0].strip()
    require(definition(base)==definition(orig))
    for name in ['partial.lean','round2.lean']:
        text=(HERE/name).read_text(encoding='utf-8-sig')
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',text))
    print('Lean log: 26 standard axiom lists. Original definition matched.')


def main():
    check_lean()
    print('Support selection, 3 and 4 rows:',check_selection(3),check_selection(4))
    for size in EXPECTED:
        m=orbit_check(size)
        key=''.join(map(str,size))
        native=check_log(f'avoid-{key}.log',size)
        portable=check_log(f'portable-{key}.log',size)
        require(native==portable)
        print(size,'labelled anchor pairs',m,'orbits',len(native),'native/portable counts identical')
    ts=list(trees())
    require(len(ts)==5)
    for t in ts:
        words(t)
    print('PASS. 513 cases, 3423849 clauses, 1526 refinements, 167 fallbacks. Five tree orbits.')


if __name__=='__main__':
    main()
