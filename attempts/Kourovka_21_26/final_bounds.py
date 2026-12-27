"""Section 13: exact small-field inequalities and final order bound."""
import json
from pathlib import Path
from bounds import F, Counter, factors, odd_primes, ordmod, v, fail

if not __debug__:
    raise RuntimeError('Assertions required.')


def planes(r):
    split = [p for p in odd_primes(r,2) if ordmod(r,p)==1]
    nonsplit = [p for p in odd_primes(r,2) if ordmod(r,p)==2]
    # Counts are absolute cardinalities on the final plane.
    if not split:
        low = 2*(r-1)
    elif r % 4 == 3:
        low = (r*r-1)//2
    else:
        low = (r-1)**2//2
    extra = 3**(2*v(r-1,3)) if 3 in split else 3**v(r+1,3)
    loss = len(split)*(2*r-1) + len(nonsplit) + extra
    assert loss < low
    return [r,low,loss]


def check():
    plane_rows = [planes(r) for r in [7,11,13,17,19,23,29]]
    print('Plane lower bounds and exclusions:',plane_rows)
    assert max(F(2,31)+F(1,4),F(6,31)+F(1,16))+F(4,31**2) < F(1,2)*F(30,31)**2
    theta = F(14,25)
    assert sum(fail(3,12,p) for p in odd_primes(3,12) if p != 13) == F(25882,531441) < theta**3
    assert 1-F(24,25)**4*F(63,64) < theta**3
    assert F(2,25) < theta**4
    assert (25-1)**2*2//3-1 > 128 and 2*2*8**2 == 256
    assert 1-F(6,7)**3*F(3,4) < F(6,7)
    rows = []
    bound = 1728*5**8
    assert 11**8*72 > bound and 3**14*200 > bound
    for r,d0 in [(3,12),(5,8),(7,8)]:
        d = d0
        while 72*r**d < bound:
            if len(factors(d)) > 1:
                assert r**d*1728 >= bound
                for h in range(72,(bound-1)//r**d+1,8):
                    if not any(p not in (2,r) and b >= (3 if d%4 else 2)
                               for p,b in Counter(factors(h)).items()):
                        continue
                    a = v(h,2)-2
                    active = [p for p in odd_primes(r,d) if h%p==0]
                    if r == 3:
                        assert d==12 and a<=3 and 13 not in active
                        low,loss = theta**3,F(25882,531441)
                    elif r == 7:
                        assert (d,h,a,active)==(8,72,1,[3])
                        low,loss = F(6,7),F(2,7)
                    elif d == 9:
                        assert (r,h,a,active)==(5,216,1,[3])
                        low,loss = theta,1-F(24,25)**4*F(63,64)
                    else:
                        assert (r,d)==(5,8)
                        if a<=2:
                            low,loss = theta**2,F(4888609,25000000)
                        elif a==3:
                            assert h in (288,864,1440,1568) and active in ([3],[7])
                            low,loss = theta**3,1-F(24,25)**4*F(63,64)
                        elif a==4:
                            assert h==576 and active==[3]
                            low,loss = theta**4,F(2,25)
                        else:
                            assert h==1152 and a==5 and active==[3]
                            rows.append([r,d,h,a,active,'two or four F25 blocks',None])
                            continue
                    assert low>loss
                    rows.append([r,d,h,a,active,str(low),str(loss)])
            d += 1
    margin = min(F(row[-2])-F(row[-1]) for row in rows if row[-1] is not None)
    print('Exclusive order bound',bound,'cases',len(rows),'by dimension',
          sorted(Counter(tuple(row[:2]) for row in rows).items()))
    print('Minimum numeric margin',margin,'structural exceptions',sum(row[-1] is None for row in rows))
    Path('final_bounds.json').write_text(json.dumps(dict(exclusive_bound=bound,planes=plane_rows,
        columns=['r','d','h','max_log2_J2','active_odd','lower_or_argument','loss'],
        cases=rows, minimum_numeric_margin=str(margin)),indent=2)+'\n')


if __name__ == '__main__':
    check()
