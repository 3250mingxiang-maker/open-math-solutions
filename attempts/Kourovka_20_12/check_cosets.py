"""Coset actions and the square exception in (14), without an index cutoff."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter


def patterns(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for new in range(max(prefix)+2):
        yield from patterns(n, prefix+(new,))


def partial_bijection(pairs):
    return len(set(pairs)) == len({a for a,b in pairs}) == len({b for a,b in pairs})


def check(exceptional):
    count = 0
    passed = Counter()
    for points in patterns(10 if exceptional else 9):
        count += 1
        o,p,q,r,s,t,u,v,w = points[:9]
        x = [(o,p),(q,o),(t,v),(u,w)]
        y = [(o,r),(q,s),(t,p),(u,q)]
        if exceptional:
            x.append((p,points[9]))
            y.append((r,points[9]))
        if not partial_bijection(x) or not partial_bijection(y):
            continue
        if not (len({p,q,r,s}) == len({q,r,s,v,w}) == 2):
            continue
        if not exceptional and len({p,r,s,t,u}) != 2:
            continue
        domain = set(points)
        if len(domain) != 2 or set(dict(x)) != domain or set(dict(y)) != domain:
            raise ValueError(("Unproved orbit",points))
        passed[(tuple(sorted(set(x))),tuple(sorted(set(y))))] += 1
    if count != (115975 if exceptional else 21147) or not passed:
        raise ValueError("Partition count")
    print('Square exception' if exceptional else 'Ordinary case', 'partitions', count)
    print('Compatible patterns', sum(passed.values()))
    for actions in sorted(passed):
        print('x and y',actions)
    print('PASS. The two-point orbit is closed under both permutations.')


def check_square():
    # Normal form x^i d^j, with x^(-1) d x = d^(-1).
    def mul(a,b):
        return (a[0]+b[0], (-a[1] if b[0]%2 else a[1])+b[1])

    def inv(a):
        return (-a[0], a[1] if a[0]%2 else -a[1])

    e,x,d = (0,0),(1,0),(0,1)
    y = mul(x,inv(d))
    P = [mul(a,b) for a in (e,inv(x)) for b in (e,x,y)]
    def singles(C):
        hist = Counter(mul(p,c) for p in P for c in C)
        return {a for a,n in hist.items() if n==1}

    if singles([e,inv(y)]) != {x,y,mul(inv(x),inv(y))}:
        raise ValueError('First square block')
    active = singles([e,d])
    if active != {inv(x),y,inv(d),mul(x,d),mul(inv(x),d)}:
        raise ValueError('Second square block')
    # Outside this finite difference set none of the old singletons is lost.
    candidates = {mul(inv(p),q) for p in P for q in active} - {e,d}
    for h in candidates:
        if len({i%3 for i,j in singles([e,d,h])}) < 2:
            raise ValueError(('One residue', h))
    print('PASS. Exact square-block singletons and',len(candidates),
          'possible extra multipliers hitting an old singleton.')


if __name__ == '__main__':
    check(False)
    check(True)
    check_square()
