from uniform_split import matrix
from certify_split import determinant, strip, root
from random import Random
from time import perf_counter
from math import factorial, gcd
import json, sys

def strip_except_1_mod_8(g):
    # Only remove primes covered by the general proof, not untested composites.
    assert g>0
    for p in (3,5,7,11,13,19,23,29,31,37,43,47,53,59,61,67,71,79,83,101,103):
        assert p%8!=1 and all(p%i for i in range(2,p))
        while g%p==0:g//=p
    return g


def prove(n, save=True):
    start=perf_counter()
    m=n//2
    D=matrix(n,extra=3*m)
    H=m if n%2 else 2*m-1
    assert H!=1 and all(v[0]==factorial(n-1)*v[H] for b,v in D)
    M=[v[1:] for b,v in D]
    w=len(M[0])
    rng = Random(10020+n)
    g=0
    tries=[]
    for _ in range(5):
        idx=rng.sample(range(len(M)),w)
        tries.append(idx)
        d=determinant([M[j] for j in idx])
        if d:g=gcd(g,abs(d))
        if g and len(tries)>1:g=strip(g,n+1)
        print(n,'trial',len(tries),'width',w,'rows',len(M),'detbits',abs(d).bit_length(),
              'residual',g if g.bit_length()<128 else str(g.bit_length())+' bits',
              's',round(perf_counter()-start,2),flush=True)
        if g and g.bit_length()<96 and strip_except_1_mod_8(g)==1:break
    if not g or strip_except_1_mod_8(g)!=1:return False
    if save:
        dest=root/'uniform_certificates'
        dest.mkdir(exist_ok=True)
        (dest/f'{n}.json').write_text(json.dumps(dict(n=n,orders=[b for b,v in D],tests=tries)),encoding='utf8')
    print('PASS uniform',n,flush=True)
    return True

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    for n in range(int(sys.argv[1]),int(sys.argv[-1])+1):
        if not prove(n): raise SystemExit(f'unresolved {n}')

