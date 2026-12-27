"""Exact inequalities for section 11, including two intermediate thresholds.
The mathematical arguments justifying the parameter reductions are in solution.md.
"""
from pathlib import Path
import json
from bounds import F, Counter, factors, odd_primes, ordmod, v, fail

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def cases(first_three, bound):
    rows = []
    # Every possible residual characteristic has r^6 * 72 < bound.
    assert 11**6 * 72 > bound
    for r in [3, 5, 7]:
        d = first_three if r == 3 else 6
        while 72 * r**d < bound:
            if len(factors(d)) > 1:
                assert r**d * 1728 >= bound
                for h in range(72, (bound-1)//r**d+1, 8):
                    # In dimension not divisible by four, an odd core
                    # of rank two and order p^2 cannot cause an obstruction.
                    needed = 3 if first_three == 12 and d % 4 else 2
                    if not any(p not in (2, r) and e >= needed
                               for p, e in Counter(factors(h)).items()):
                        continue
                    assert h < 1728
                    a = v(h, 2)-2
                    assert 1 <= a <= 4
                    active = [p for p in odd_primes(r, d) if h % p == 0]
                    if r == 7:
                        assert (d, h, a, active) in [(6, 72, 1, [3]), (6, 216, 1, [3])]
                        low = F(6, 7)
                    else:
                        low = F(14, 25)**a
                    # For p-part <= p^2 the action is abelian and at most
                    # v_p(h) irreducible summands kill the kernel of the image.
                    loss = F(0)
                    for p in active:
                        b = v(h, p)
                        if (r,d,p,b) == (7,6,3,3):
                            cost = 1-F(6,7)**6*F(3,4)**2
                        elif b <= 2:
                            cost = F(b, r**ordmod(r, p))
                            if d//ordmod(r, p) < 2*p:
                                cost = min(cost, fail(r, d, p))
                        else:
                            cost = fail(r, d, p)
                        loss += cost
                    assert low > loss, (r, d, h, low, loss)
                    rows.append([r, d, h, a, active, str(low), str(loss)])
            d += 1
    print('Bound', bound, 'cases', len(rows), 'dimensions',
          sorted(Counter(tuple(row[:2]) for row in rows).items()))
    margin = min(F(lo)-F(cost) for *_, lo, cost in rows)
    print('Minimum certified margin', margin)
    return dict(exclusive_bound=bound, first_unhandled_dimension_F3=first_three,
                columns=['r', 'd', 'h', 'max_log2_J2', 'active_odd', 'lower_fraction', 'odd_loss'],
                minimum_margin=str(margin), cases=rows)


if __name__ == '__main__':
    # Independent checks of the coarse uniform bounds also given in the text.
    theta = F(14, 25)
    assert sum(fail(3, 7, p) for p in odd_primes(3, 7)) == F(202, 2187) < theta**4
    assert sum(fail(3, 9, p) for p in odd_primes(3, 9) if p != 13) < theta**4
    assert F(2, 27) < theta**4
    assert sum(fail(5, 6, p) for p in odd_primes(5, 6)) < theta**3
    assert F(2, 25) < theta**4 and F(2, 7) < F(6, 7)
    assert 1-F(6,7)**6*F(3,4)**2 < F(6,7)
    assert [p for p in odd_primes(3,11) if ordmod(3,p) <= 5] == [5,11,13]
    assert [ordmod(3,p) for p in (5,11,13)] == [4,5,3]
    assert F(3*16,81-2) < 1
    results = [cases(6, 1728*3**6), cases(8, 1728*3**8), cases(12, 1728*5**6)]
    Path('structural_bounds.json').write_text(json.dumps(results, indent=2)+'\n')
