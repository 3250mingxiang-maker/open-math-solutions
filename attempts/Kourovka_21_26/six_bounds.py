"""Exact parameter and loss checks for section 12.5. No group catalog needed."""
import json
from pathlib import Path
from bounds import F, Counter, factors, odd_primes, v, fail

if not __debug__:
    raise RuntimeError('Assertions required.')


def main():
    limit = 1728*7**6
    assert 13**6*72 > limit
    assert odd_primes(25,3) == [3, 7, 13, 31]
    assert F(24,25)**3*F(2,3) > sum(fail(25,3,p) for p in odd_primes(25,3))
    assert sum(fail(5,8,p) for p in odd_primes(5,8)) == F(4888609,25000000)
    assert F(4888609,25000000) < F(14,25)**2
    assert F(2,25) < F(14,25)**3
    assert 3*6**2+6**3*F(3,4) == 270
    assert F(146,343)+F(1,7**4) < F(24,49)
    assert 1-F(6,7)**3*F(3,4)+F(1,7**4) < F(6,7)**2
    rows = []
    omitted = []
    for r,d0 in [(3,12),(5,8),(7,6),(11,6)]:
        d = d0
        while 72*r**d < limit:
            if len(factors(d)) > 1:
                assert r**d*1728 >= limit
                for h in range(72, (limit-1)//r**d+1, 8):
                    need = 3 if d%4 else 2
                    eligible = sorted(p for p,b in Counter(factors(h)).items()
                                      if p not in (2,r) and b >= need)
                    if not eligible:
                        continue
                    assert h < 1728
                    a = v(h,2)-2
                    if r == 3:
                        assert (d,h,a,eligible) == (12,200,1,[5])
                        low,loss = F(2,3),F(2,81)
                    elif r == 5:
                        assert d == 8 and a <= 3
                        if a == 3:
                            assert h == 288
                            low,loss = F(14,25)**3,F(2,25)
                        else:
                            low,loss = F(14,25)**2,F(4888609,25000000)
                    else:
                        assert (r,d) == (7,6)
                        if 3 not in eligible:
                            assert h == 1000 and eligible == [5]
                            omitted.append([r,d,h,'Sylow 5 in GL6(7) cyclic'])
                            continue
                        assert a <= 3 and v(h,3) <= 4
                        assert set(p for p in odd_primes(7,6) if h%p==0) <= {3,5}
                        if v(h,3) == 4:
                            assert a <= 2
                            low,loss = F(6,7)**2,1-F(6,7)**3*F(3,4)+F(1,7**4)
                        else:
                            low,loss = F(24,49),F(146,343)+F(1,7**4)
                    assert low > loss
                    rows.append([r,d,h,a,str(low),str(loss)])
            d += 1
    margin = min(F(row[-2])-F(row[-1]) for row in rows)
    print('Exclusive order bound',limit,'numeric cases',len(rows),'cyclic exclusions',omitted)
    print('Dimensions',sorted(Counter(tuple(row[:2]) for row in rows).items()),'minimum margin',margin)
    Path('six_bounds.json').write_text(json.dumps(dict(exclusive_bound=limit,
        columns=['r','d','h','max_log2_J2','lower_fraction','odd_loss'],
        cases=rows, omitted=omitted, minimum_margin=str(margin)),indent=2)+'\n')


if __name__ == '__main__':
    main()
