"""Direct check of the class product lemma of type_A.md in small ranks.
Here gcd(n,q-epsilon)=1, so S projects faithfully and D=S times its center.
The field characteristic is p. No character values enter the computation.
"""
from collections import Counter
from math import gcd
from models import model, field_size
from enumerate_small import ONE, closure, inverse, basis, conjugacy_class


def prime_to_p(g, p):
    # A permutation has p'-order iff every cycle has p'-length.
    done = bytearray(256)
    for i, j in enumerate(g):
        if i == j or done[i]:
            continue
        done[i] = 1
        k = 1
        while j != i:
            done[j] = 1
            j = g[j]
            k += 1
        if k % p == 0:
            return False
    return True


def check(spec):
    f, n, q = spec
    assert n in (3,4) and gcd(n, q-(1 if f == 'L' else -1)) == 1
    p, _ = field_size(q)
    order, perms = model(*spec)
    assert len(perms[0]) <= 256
    G = closure([bytes(g.tolist()) + ONE[len(g):] for g in perms])
    assert len(G) == order
    gens = basis(G)
    labels, reps, v = {}, [], []
    while G:
        x = next(iter(G))
        C = conjugacy_class(x, gens)
        assert C <= G
        G.difference_update(C)
        if not prime_to_p(x, p):
            continue
        cen, rem = divmod(order, len(C))
        assert rem == 0
        power = 0
        while cen % q == 0:
            cen //= q
            power += 1
        assert cen % p
        # v_q(C)=sum binom(m_i,2). In dimension 3 the cap forces 1+1+1.
        # In dimension 4 the allowed partitions give 0, 1 and 2,
        # with 2 corresponding precisely to the exceptional 2+2.
        if power > (0 if n == 3 else 2):
            continue
        labels.update(dict.fromkeys(C, len(reps)))
        reps.append(x)
        v.append(power)
    assert reps and min(v) == 0
    inv = [(inverse(x), i) for x,i in labels.items()]
    tested = omitted = zero = multiple = 0
    for z, vz in zip(reps,v):
        if vz != 0:
            continue
        hits = Counter((i, labels.get(xi.translate(z))) for xi,i in inv)
        for i in range(len(reps)):
            for j in range(len(reps)):
                count = hits[i,j]
                if v[i] == v[j] == 2:
                    omitted += 1
                    zero += count == 0
                    multiple += count % p == 0
                else:
                    assert count % p != 0, (spec,i,j,count)
                    tested += 1
    assert tested > 0
    print(spec, 'eligible classes by centralizer exponent', sorted(Counter(v).items()),
          'triples checked', tested, 'excluded triples', omitted,
          'of which zero', zero, 'and divisible by p (including zero)', multiple)
    return tested


if __name__ == '__main__':
    specs = [('L',3,3), ('L',4,2), ('U',3,3), ('U',3,4), ('U',4,2)]
    print('Verified ordered class triples:',sum(map(check,specs)))
