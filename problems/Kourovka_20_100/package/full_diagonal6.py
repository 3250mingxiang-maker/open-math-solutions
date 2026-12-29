"""Cross-check the prime ranges, every exceptional test, and all
whole power-series rows via the differential equation, without the logarithm.
Use a monic product tree independent of central_verify.elementary.
"""
from recheck_central import poly,prime
from diagonal5 import diagonal
from collections import Counter,defaultdict
from math import gcd
from time import perf_counter
from pathlib import Path
import sys

def check(lo,hi):
    start=perf_counter()
    rows=defaultdict(dict)
    stats=Counter()
    for line in Path('diagonal5.txt').read_text(encoding='ascii').splitlines():
        n,p,q,j,v=map(int,line.split())
        if not lo<=p<=hi:continue
        assert 16385<=n<=65536 and p%8==1 and prime(p)
        assert p-1-n>6144 and 2*(p-1)<5*n and 200*(p-n)>9*(p-1)
        assert n not in rows[p] and j in (n//2,(n+1)//2) and 0<v<p and gcd(q,p-1)==1
        rows[p][n]=(q,j,v)
        stats[q]+=1
    count=total=series=verified=0
    for p in range(lo,hi+1):
        if p%8!=1 or not prime(p):continue
        lower=max(16385,(2*p+3)//5)
        upper=min(65536,p-6146,p-(9*(p-1)//200+1))
        if lower>upper:continue
        def needed(n):
            return 16385<=n<=65536 and p-1-n>6144 and 2*(p-1)<5*n and 200*(p-n)>9*(p-1)
        assert needed(lower) and needed(upper) and not needed(lower-1) and not needed(upper+1)
        count+=1
        total+=upper-lower+1
        if True:
            # Differentiate z U^2 = -log(1-zU).  Constant term 1
            # and the equation uniquely determine all tested coefficients.
            size=upper//2+1
            u,v=diagonal(p,size)
            assert u[0]==1 and v==(u*u).truncate(size)
            w=u.left_shift(1)
            assert (v.left_shift(1).derivative()*(1-w)).truncate(size)==w.derivative()
            assert set(n for n in range(lower,upper+1) if not (u,v)[n%2][n//2])==set(rows.get(p,{}))
            series+=1
        for n,(q,j,r) in rows.get(p,{}).items():
            a=poly(n,p,q)
            assert int(a[n-j])==r
            if q==1: assert not a[n-n//2]
            verified+=1
        if count%500==0:print('replayed',count,'primes',verified,'witnesses',round(perf_counter()-start,2),flush=True)
    assert series==count==3104 and total==59911908 and verified==sum(stats.values())==867
    print('PASS replay',lo,hi,'primes',count,'pairs',total,'whole rows',series,'witnesses',verified,'powers',dict(sorted(stats.items())),'seconds',round(perf_counter()-start,2),flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    check(*map(int,sys.argv[1:]))



