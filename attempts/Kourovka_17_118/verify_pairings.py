"""Determinant tensors for the two-letter norm condition (1).
Each matching pair of parentheses contributes det(v_i, v_j).
Expand on the standard basis, then check the result on every capped input.
"""
from collections import Counter
from itertools import product
from verify_top import check

data={
    5:[('()()()()', 4), ('(()()())', 1), ('(())()()', 4),
       ('()(())()', 1), ('()()(())', 4)],
    7:[('()()()()()()', 6), ('((()()())())', 2), ('((()()()))()', 2),
       ('((()())()())', 3), ('((()())())()', 3), ('((()()))()()', 4),
       ('((())()())()', 6), ('((())())()()', 4), ('((()))()()()', 6),
       ('(()()()()())', 4), ('(()()()())()', 5), ('(()()())()()', 1),
       ('(()())()()()', 3), ('()((()())())', 3), ('((()()))(())', 4),
       ('((())())(())', 5)]
}

def expand(p):
    q=p-1
    out=Counter()
    for word,c in data[p]:
        assert len(word)==2*q and set(word)==set('()') and 0<c<p
        stack=[]
        pairs=[]
        for j,a in enumerate(word):
            if a=='(':stack.append(j)
            else:pairs.append((stack.pop(),j))
        assert not stack and len(pairs)==q
        for bits in product((0,1),repeat=q):
            w=['']*(2*q)
            for b,(i,j) in zip(bits,pairs):
                w[i],w[j]='xy'[b],'yx'[b]
            out[''.join(w)] += (-1)**sum(bits)*c
    return {k:v%p for k,v in out.items() if v%p}

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    for p in data:
        print('Diagrams:',len(data[p]))
        check(p,expand(p))
