"""Check the two most delicate small permutation counts without the submitted model.
Use the exceptional PSL4(2) = A8 isomorphism. Exhaustive closure, no cutoff.
"""
from itertools import permutations, combinations
from collections import Counter
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions required")

one=bytes(range(8))

def cycle(letters):
    row=bytearray(range(8))
    for a,b in zip(letters,letters[1:]+letters[:1]):
        row[a]=b
    return bytes(row)

def closure(gens):
    todo=[one]
    seen={one}
    tables=[bytes.maketrans(one,g) for g in gens]
    for x in todo:
        for g in tables:
            y=x.translate(g)
            if y not in seen:
                todo.append(y)
                seen.add(y)
    return len(seen)

# One representative per cyclic order-five group. Every nonidentity element
# has a unique five-letter support and four generators give the same subgroup.
five=set()
for support in combinations(range(8),5):
    for rest in permutations(support[1:]):
        v=(support[0],)+rest
        five.add(min(cycle(tuple(v[i*j%5] for i in range(5))) for j in (1,2,3,4)))
assert len(five)==336
three=[cycle((0,1,2)),cycle((3,4,5))]
assert closure(three)==9 and factorial(8)//2==20160
for left,expected in [([cycle((0,1,2,3,4))],{5:1,60:20,360:75,2520:180,20160:60}),
                      (three,{180:12,360:36,2520:180,20160:108})]:
    counts=Counter(closure(left+[v]) for v in five)
    print('Fixed Sylow order',closure(left),'join orders',sorted(counts.items()))
    assert counts==expected
print('A8 independent exhaustive counts passed.')
