"""Audit the two disjoint completed ranges for (4,3,5) and list the residual anchors."""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from itertools import permutations, product
from pathlib import Path
from audit_round2 import all_pairs, move, require
from avoid_search import shapes, normalize
from tree_search import reduce_word

HERE = Path(__file__).resolve().parent
REMAINING = {
    71: ((1, (0,1), (0,1)), (1, (0,2), (0,2))),
    72: ((1, (0,1), (0,1)), (1, (0,2), (1,2))),
    85: ((1, (0,1), (0,2)), (1, (1,2), (1,2))),
}


def check_slice(name, first, stop):
    lines=(HERE/name).read_text(encoding='utf-8-sig').splitlines()
    require(lines[0] == f'sizes (4, 3, 5) normalized shapes 86 slice {first} {stop}')
    require(len(lines) == stop-first+3)
    totals = [0,0,0,0]
    for k,line in enumerate(lines[2:-1],first):
        row=line.split()
        require(len(row)==8 and int(row[0])==k and row[5:7]==['UNSAT','x2'])
        totals[0] += 1
        for j in (1,2,3):
            totals[j] += int(row[j+1])
    require(lines[-1].startswith(f'PASS (4, 3, 5) cases, clauses, refinements, slow {totals} seconds '))
    print('Covered interval',first,stop-1,'totals',totals)
    return set(range(first, stop))


def deep_result(k, rep):
    raw=(HERE/f'deep-{k}.log').read_bytes()
    lines=raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()
    require(lines[0].startswith(f'index {k} anchors {rep[0]} {rep[1]} base '))
    for j in range(2):
        require(lines[1+j].startswith(f'stage {j} pivots '))
    if len(lines)==4 and lines[3].startswith(f'UNRESOLVED {k} '):
        print('Inconclusive',lines[3])
        return False
    require(len(lines)==5)
    ca,gl=lines[3].split(),lines[4].split()
    require(ca[:3]==['CaDiCaL','UNSAT',str(k)] and gl[:2]==['PASS',str(k)])
    require(ca[3:6]==gl[2:5] and gl[5:7]==['UNSAT','x2'])
    require(all(int(x)>=0 for x in gl[2:5]))
    print('Verified log',lines[4])
    return True


def main(deep):
    reps=list(shapes(4,3,5))
    require(len(reps)==86)
    seen=set()
    for a,b in reps:
        orbit={(move(a,q),move(b,q)) for q in permutations(range(3))}
        require(not (seen&orbit))
        seen |= orbit
        A,B,C,aa,cc=normalize(4,3,5,a,b)
        for i,j,k,t in aa:
            require(reduce_word(A[i]+B[j])==reduce_word(A[k]+B[t]))
        for i,j,k,t in cc:
            require(reduce_word(B[j]+C[i])==reduce_word(B[t]+C[k]))
    require(seen==set(product(all_pairs(4,3), all_pairs(5,3))))
    done=check_slice('checked-435a.log',0,71) | check_slice('checked-435b.log',73,85)
    remainder={i:r for i,r in enumerate(reps) if i not in done}
    require(remainder==REMAINING)
    print('PASS.',len(seen),'labelled anchor pairs, 86 orbits,',len(done),'two-engine exclusions.')
    for k,r in remainder.items():
        print('Outside these two slices',k,r)
    if deep:
        for k,r in remainder.items():
            if deep_result(k,r):
                done.add(k)
        print('Including two-pivot jobs:',len(done),'of',len(reps),'excluded.')
        print('Unresolved:',sorted(set(range(len(reps)))-done))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deep',action='store_true',help='also audit all three two-pivot logs')
    main(parser.parse_args().deep)
