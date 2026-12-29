"""Exact search for distinct products. Python 3.12, standard library only."""
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, isqrt
from random import Random
from argparse import ArgumentParser


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def find(rows):
    """Select one entry per row, with different columns and different values."""
    n = len(rows)
    assert all(len(row) == n for row in rows)
    # A valid greedy fast path is useful, but failure must search all branches.
    cols = (1 << n) - 1
    answer = [-1] * n
    bits = [[1 << x for x in row] for row in rows]
    def visit(i, avail, used):
        if not avail:
            return True
        choices = avail
        while choices:
            b = choices & -choices
            choices ^= b
            j = b.bit_length() - 1
            v = bits[i][j]
            if v & used:
                continue
            answer[i] = j
            if visit(i+1, avail ^ b, used | v):
                return True
        return False
    if not visit(0, cols, 0):
        return None
    assert sorted(answer) == list(range(n))
    assert len({row[j] for row, j in zip(rows, answer)}) == n
    return tuple(answer)


def check_prime(p, repetitions=False):
    # Normalize under simultaneous dilation so one entry is 1.
    # For sets, keep one representative in each orbit, and count its size.
    assert prime(p)
    count = orbits = 0
    for n in range(1, p-1):
        total = 0
        choose = combinations_with_replacement if repetitions else combinations
        for tail in choose(range(1 if repetitions else 2, p), n-1):
            A = (1,) + tail
            norms = [tuple(sorted((x * pow(y, -1, p)) % p for x in A)) for y in set(A)]
            if min(norms) != A:
                continue
            stab = norms.count(A)
            assert (p-1) % stab == 0
            total += (p-1)//stab
            orbits += 1
            rows = [[a*i % p for i in range(1, n+1)] for a in A]
            if find(rows) is None:
                assert n > 9 or all(len({rows[i][j] for i,j in enumerate(pi)}) < n
                                    for pi in permutations(range(n)))
                print('FAILED', p, n, A, 'multiplicities', repetitions, flush=True)
                return False
        assert total == comb(p+n-2 if repetitions else p-1, n)
        count += total
    print('multisets' if repetitions else 'sets', 'p', p, 'checked', count,
          'dilation orbits', orbits, flush=True)
    return True


def bad_extensions(m, k, repeats):
    """How many single replacements can obstruct a transversal in C_m?"""
    choose = combinations_with_replacement if repeats else combinations
    worst = 0
    eg = None
    for tail in choose(range(0 if repeats else 1, m), k-1):
        A = (0,) + tail
        if min(tuple(sorted((x-y) % m for x in A)) for y in set(A)) != A:
            continue
        for tailB in combinations(range(1, m), k-2):
            B = (0,) + tailB
            if min(tuple(sorted((x-y) % m for x in B)) for y in B) != B:
                continue
            bad = [t for t in range(m) if t not in B and find(
                [[(a+b) % m for b in B+(t,)] for a in A]) is None]
            if len(bad) > worst:
                worst, eg = len(bad), (A, B, bad)
    print('extensions', m, k, repeats, worst, eg, flush=True)


def try_switch(A, p, rng):
    """One attempt, guaranteed through the penultimate label by path reversal."""
    free = list(range(1,len(A)+1))
    rng.shuffle(free)
    labels = list(A)
    rng.shuffle(labels)
    placed = {}  # keyed by current product
    for a in labels[:-1]:
        s,t = free.pop(),free.pop()
        wanted = t*a % p
        path = []
        target = wanted
        while target in placed:
            old, label = placed.pop(target)
            target = s*label % p
            path.append((target,s,label))
            s = old
        for val,b,x in path:
            assert val not in placed
            placed[val] = (b,x)
        assert wanted not in placed
        placed[wanted] = (t,a)
        free.append(s)
    assert len(free)==1
    t,a = free[0],labels[-1]
    if t*a%p in placed:
        return None
    placed[t*a%p] = (t,a)
    ordered = [x for b,x in sorted(placed.values())]
    assert sorted(ordered) == sorted(A)
    assert len({i*x%p for i,x in enumerate(ordered,1)}) == len(A)
    return ordered


def stress():
    rng = Random(20100)
    for p in (23, 29, 31, 37, 41, 53, 61, 97, 127):
        assert prime(p)
        trials = 0
        worst = 0
        for n in sorted({p//3, (p-1)//2, (p+1)//2, p-5, p-3, p-2}):
            cases = [list(range(1,n+1)), [pow(i,-1,p) for i in range(1,n+1)],
                     [(1+i//2) if i%2==0 else p-(1+i//2) for i in range(n)]]
            cases += [rng.sample(range(1,p),n) for _ in range(40)]
            for A in cases:
                assert len(set(A))==n and min(A)>0 and max(A)<p
                for attempt in range(1,5001):
                    if try_switch(A,p,rng) is not None:
                        break
                else:
                    raise RuntimeError(('search inconclusive',p,n,A))
                worst=max(worst,attempt)
                trials += 1
        print('stress p',p,'witnesses',trials,'max attempts',worst,flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('mode', choices=['sets','multisets','extensions','stress'])
    parser.add_argument('limit', type=int, nargs='?', default=17)
    args = parser.parse_args()
    if args.mode == 'stress':
        stress()
    elif args.mode == 'extensions':
        for m in range(3, args.limit+1):
            for k in range(2,m):
                bad_extensions(m,k,False)
    else:
        for p in range(3,args.limit+1):
            if prime(p) and not check_prime(p, args.mode == 'multisets'):
                break
