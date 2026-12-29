"""Recheck the exceptional *root-system arithmetic* of solution.md.

Only integer Cartan matrices, root reflections, induced subdiagrams, and
factorials. The use of isolated-element theory itself is a paper input.
"""
from functools import cache
from itertools import product
from math import factorial
import json
from pathlib import Path


def cartan(n, edges):
    C = [[2 * (i == j) for j in range(n)] for i in range(n)]
    for i, j in edges:
        C[i][j] = C[j][i] = -1
    return C


def mat(C):
    return tuple(tuple(row) for row in C)


def exceptional(name):
    n = int(name[1])
    if name[0] == "E":
        return mat(cartan(n, [(0, 2), (1, 3)] + [(i,i+1) for i in range(2,n-1)]))
    C = cartan(n, [(i,i+1) for i in range(n-1)])
    if name == "F4":
        C[2][1] = -2
    elif name == "G2":
        C[0][1] = -3
    else:
        raise ValueError(name)
    return mat(C)


def sub(C, I):
    return tuple(tuple(C[i][j] for j in I) for i in I)


def components(C):
    left = set(range(len(C)))
    while left:
        todo = [left.pop()]
        for v in todo:
            more = [j for j in sorted(left) if C[v][j]]
            todo.extend(more)
            left.difference_update(more)
        yield sub(C, sorted(todo))


@cache
def highest(C):
    n = len(C)
    todo = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    seen = set(todo)
    for v in todo:
        for i in range(n):
            u = list(v)
            u[i] -= sum(a*b for a,b in zip(C[i], v))
            w = tuple(u)
            if w not in seen:
                todo.append(w)
                seen.add(w)
    h = max(todo, key=sum)
    assert all(x <= y for x, y in zip(map(max, zip(*todo)), h))
    return h, len(todo)


def series(C):
    n = len(C)
    assert n and all(C[i][j] == C[j][i] for i in range(n) for j in range(n))
    count = highest(C)[1]
    if count == n*(n+1):
        return f"A{n}"
    if count == 2*n*(n-1):
        return f"D{n}"
    assert (n,count) in {(6,72), (7,126), (8,240)}
    return f"E{n}"


def type_of(C):
    return tuple(sorted(series(B) for B in components(C)))


def ord3(n):
    assert n > 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


DEGREES = {"E6": (2,5,6,8,9,12), "E7": (2,6,8,10,12,14,18),
           "E8": (2,8,12,14,18,20,24,30)}


def weyl3(types):
    total = 0
    for t in types:
        n = int(t[1:])
        if t[0] == "A":
            total += ord3(factorial(n+1))
        elif t[0] == "D":
            total += ord3(2**(n-1)*factorial(n))
        else:
            total += sum(ord3(d) for d in DEGREES[t])
    return total


def proper_subsets(n):
    for mask in range((1 << n)-1):
        yield tuple(i for i in range(n) if (mask >> i) & 1)


def isolated_options(C):
    """In a connected simply laced diagram, delete the node of mark 3."""
    h, _ = highest(C)
    yield False, (series(C),)
    n = len(C)
    marks = [-sum(a*b for a,b in zip(row,h)) for row in C]
    ext = tuple(row+(v,) for row,v in zip(C, marks)) + (tuple(marks)+(2,),)
    for i, x in enumerate(h):
        if x == 3:
            yield True, type_of(sub(ext, [j for j in range(n+1) if j != i]))


def check():
    results = {}
    for name, nr in [("G2",12),("F4",48),("E6",72),("E7",126),("E8",240)]:
        C = exceptional(name)
        h, N = highest(C)
        assert N == nr and max(h) < 9
        data = {"roots": N, "highest_coefficients": h}
        results[name] = data
        proper = [sub(C,I) for I in proper_subsets(len(C))]
        data["proper_standard_subsets"] = len(proper)
        maxmark = max(max(highest(B)[0]) for M in proper for B in components(M))
        data["max_proper_mark"] = maxmark
        assert maxmark < (5 if name in ("E7","E8") else 3)
        if name[0] != "E":
            continue
        w = weyl3((name,))
        data["v3_W"] = w
        data["max_v3_W_proper_Levi"] = max(weyl3(type_of(M)) for M in proper)
        if name == "E6":
            assert data["max_v3_W_proper_Levi"] == 2 and w == 4
        possible = set()
        for M in proper:
            for choices in product(*(list(isolated_options(B)) for B in components(M))):
                if not any(b for b,_ in choices):
                    continue
                t = tuple(sorted(a for _,types in choices for a in types))
                assert weyl3(t) < w
                possible.add(("+".join(type_of(M)), "+".join(t), weyl3(t)))
        data["non_Levi_3_cases"] = sorted(possible)
        assert bool(possible) == (name != "E6")
        if possible:
            assert max(r[2] for r in possible) == 3
    # Check the order formula valuation identities on both residue classes at
    # every small q coprime to 3. The general argument is LTE in the paper.
    for q in range(2,1001):
        if q % 3 == 0:
            continue
        e = 1 if q % 3 == 1 else -1
        b = ord3(q-e)
        for name, ds in DEGREES.items():
            v = sum(ord3(q**d - e**d) for d in ds)
            assert v == len(ds)*b + weyl3((name,))
    return results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled")
    print(json.dumps(check(), indent=2))
