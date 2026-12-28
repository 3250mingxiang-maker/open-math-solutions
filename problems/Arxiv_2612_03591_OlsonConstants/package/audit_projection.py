"""Independent check for the prime projection table, plus direct quotient tests.
Only the standard library. See projection.md for the paper proof.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from math import comb, gcd, prod, isqrt
from pathlib import Path


@lru_cache(None)
def primary(n):
    fac = []
    d = 2
    while d*d <= n:
        if n % d:
            d += 1
            continue
        r = 1
        while n % d == 0:
            n //= d
            r *= d
        fac.append((d,r))
    return tuple(fac) if n == 1 else tuple(fac+[(n,n)])


@lru_cache(None)
def types(n):
    # Split each primary part into a nondecreasing tuple of prime powers.
    def lists(t, a):
        if a == 1:
            return [()]
        p, = primary(a)
        rows = []
        b = p[0]
        while b <= a:
            if b >= t:
                rows += [(b,)+suffix for suffix in lists(b,a//b)]
            b *= p[0]
        return rows

    rows = []
    for choice in product(*(lists(1,d) for p,d in primary(n))):
        w = max(map(len,choice),default=0)
        padded = [(1,)*(w-len(row))+row for row in choice]
        rows.append(tuple(map(prod,zip(*padded))))
    assert len(rows) == len(set(rows))
    return tuple(sorted(rows))


def allowance(h, v, e):
    """An upper bound on the loss, and whether equality requires two maximizers."""
    if h == v:
        return 0,False
    if e < 3:
        return ((h+v)//2 if e == 1 else 2*v),True
    if v == 1:
        return (2,True) if h % 3 == 0 or h % 5 == 0 else (1,False)
    a = 4 if h//v == 2 else 2
    if v >= 4:
        first_bad = max(1,(h+1-3*v)//4+1)
        a = max(a,e*(v-first_bad*(e-2)))
    return a,True


@lru_cache(None)
def cyclic(n):
    size = isqrt(2*n-1)
    assert size**2 < 2*n <= (size+1)**2
    if n % 2 == 0:
        ds = [n//2]+[j+b*n//2 for j in range(1,size) for b in (0,1)]
    elif (size+1)*size < 2*n:
        ds = list(range(1,size+1))
    elif size*(size+1) <= 2*n+2:
        ds = [1,n-2]+list(range(3,size+1))
    elif size % 5 == 2 and n*2 == size*(size+1)-6 and n % 25 == 0:
        h = n//5
        ds = [h,2*h]+[i*h+j for i in range(5) for j in range(1,size//5+1)]
    else:
        ds = list(range(1,size))
        size -= 1
    ds = ds[:size]
    assert len(ds) == len(set(ds)) == size
    seen = 0
    mask = (1<<n)-1
    for x in ds:
        assert 0 < x < n
        shifted = (1 | seen)<<x
        seen |= (shifted & mask) | (shifted >> n)
    assert seen % 2 == 0
    return size


def check_switch(v,m,p,t):
    """Test all admissible histograms for the negative half of a character.
    Track all attainable amounts to switch, ignoring amounts larger than
    the gap to the next character. The positive half needs no subset sums.
    """
    assert v>=4 and m*m>=2*v*p and type(t) is int and 0<t<=m
    gap=min(abs(m-v*t)-v//4,v*t//2)
    budget=p-1-(m*t-v*t*t//2)
    assert 0<=budget<gap
    sides=[]
    for sign in [1,-1]:
        choices=[(r,(r-t)*(r-t+sign)//2) for r in range(m+1)]
        choices=[(r,x) for r,x in choices if x<=budget]
        states={(0,0,1)}
        for _ in range(v//2):
            new=set()
            for count,spent,mask in states:
                for r,x in choices:
                    if spent+x>budget or count+r>m:
                        continue
                    reach=1 if sign==1 else (mask|(mask<<r))% (1<<gap)
                    new.add((count+r,spent+x,reach))
            states=new
        sides.append(states)
    for n,c,reach in sides[1]:
        for i in range(budget-c+1):
            if (m-n,i,1) in sides[0]:
                assert any((reach>>j)&1 and budget<c+i+j<gap-budget for j in range(gap))


def discrepancy():
    # Worst over d occurs at one for k >= 2. Check the two elementary
    # bounds on D by looking for a successful Hamming radius if needed.
    checks=0
    for q in range(8):
        w=1<<q
        for k in range(2,w):
            num=2*w*(k+2)-(k+1)**2
            if min(k,w-k)*2*w>=num:
                j=next(j for j in range(k+1) if (k-2*j-2)*2*w<num)
                assert w*sum(comb(k,z) for z in range(j+1))<2**k
            checks+=1
    print('Verified',checks,'discrepancy bounds at small quotient sizes')


def check(g, m, reason):
    assert type(m) is int
    n = prod(g)
    # Check the exact cyclic target, including the extra exclusion in
    # noncyclic groups of odd order 25*s*(s+1)/2.
    k=cyclic(n)
    strict=len(g)>1 and n%2 and n%25==0 and any(
        2*n==25*s*(s+1) for s in range(1,k+1))
    assert m == k+1-int(strict)
    assert (m-1)**2 < 2*n
    if reason == []:
        return
    if reason == ['generators']:
        assert len(primary(n)) == 1 and sum(g)-len(g) < m
        return
    if reason in (['field'],['binary-field']):
        odd = n if reason == ['field'] else n//2
        (p,r), = primary(odd)
        assert p != 2 and n == (1 if reason == ['field'] else 2)*r
        assert g[-1] == p*(n//r)
        assert (m*(m+1) if reason==['field'] else m*m) >= 2*n
        return
    if reason in (['cover'],['balance']):
        ((two,k),(p,r)) = primary(n)
        assert two == 2 and p > 2 and g[-1] % 4 != 0
        cap = sum(gcd(x,r)-1 for x in g)
        if reason==['cover']:
            assert k*sum(comb(m,j) for j in range(cap+1)) < 1 << m
        else:
            for pairs in range(m//2+1):
                left=m-2*pairs
                if left>k or pairs>cap:
                    continue
                if max(0,left-k//2)+pairs<=cap:
                    ball=sum(comb(left,i) for i in range(cap-pairs+1))
                    assert k*ball<2**left
        return
    if reason[0]=='switch':
        _,t = reason
        ((two,v),(p,odd))=primary(n)
        assert two==2 and g[-1]==2*p
        check_switch(v,m,odd,t)
        return
    if reason[0] == 'parity':
        tag,t = reason
        ((two,v),(p,w)) = primary(n)
        assert type(t) is int and t > 0 and two == 2 and g[-1] == 2*p
        assert t*(2*m-v*t) > 2*(w-1)
        return
    key,p,t = reason
    assert key == 'prime'
    assert type(p) is type(t) is int and t > 0 and p > 2 and (p,p) in primary(p) and n%p == 0
    v = prod(gcd(x,2) for x in g)
    h = n//p
    # Recompute (6) for each possible number d of deleted involutions.
    a = v.bit_length()-1
    loss,strict = allowance(h,v,t)
    if v == 2 and h > 2:
        # Section 8. At an empty involution row the primal cost
        # drops by the entire triangular number t(t-1)/2.
        loss = max(1, loss-t*(t-1)//2)
        assert strict
    for d in range(a+1):
        # The character is negative at a maximum of floor(v/2)-d
        # rows after correcting the d independently prescribed values.
        neg = v//2-d
        assert neg >= 0
        floor = 2*t*(m-d)+(v-2*neg)*t-h*t*t-2*loss
        assert floor % 2 == 0
        if floor == 2*p-2:
            assert strict
        else:
            assert floor >= 2*p, (g,m,reason,floor,d)


def table(data, first, last):
    assert set(data) == {'first','last','proof'} and data['first']==first and data['last']==last
    expected = (g for n in range(first,last+1) for g in types(n))
    reasons = Counter()
    missed = set()
    for (g,m,how),e in zip(data['proof'],expected,strict=True):
        assert all(type(a) is int for a in g) and tuple(g) == e
        check(e,m,how)
        if how:
            reasons[how[0]] += 1
        else:
            missed.add(prod(g))
    print('Verified',sum(reasons.values()),'of',len(data['proof']),'group types')
    print('All types covered at',last-first+1-len(missed),'orders',dict(reasons))


def mutations(data,first,last):
    corrupt = []
    for g,m,how in data['proof']:
        if how and how[0] == 'prime':
            corrupt = [(g,m,['prime',4,how[2]]),(g,m,['prime',how[1],0]),
                       (g,m,['prime',how[1],2*m+1]),(g,m-1,how)]
            break
    assert len(corrupt) == 4
    for args in corrupt:
        try:
            check(*args)
        except AssertionError:
            continue
        raise ValueError(('accepted',args))
    for row in (data['proof'][1:],[data['proof'][0]]+data['proof']):
        try:
            table(dict(data,proof=row),first,last)
        except (ValueError,AssertionError):
            continue
        raise ValueError('damaged group coverage accepted')
    print('Six table mutations rejected')


def direct(g,limit):
    """Enumerate every size vector up to the indicated per-row cap.
    For each vector track the exact optimum and multiplicity at every
    reachable point, without imbalance or density pruning."""
    points = list(product(*(range(d) for d in g)))
    h = len(points)
    inv = [tuple(-a % d for a,d in zip(x,g)) for x in points]
    pairs = [x for x,y in zip(points,inv) if x < y]
    v = h-2*len(pairs)
    ix = {x:i for i,x in enumerate(points)}
    rules = [allowance(h,v,e) for e in range(1,8)]
    shifts = [[[ix[tuple((a+t*b)%d for a,b,d in zip(x,y,g))] for x in points]
               for t in range(limit+1)] for y in pairs]
    rows = states = 0

    def walk(i,count,reachable):
        nonlocal rows,states
        if i == len(pairs):
            rows += 1
            states += len(reachable)
            best,ways = min(reachable.values())
            for ell,(a,force) in enumerate(rules,1):
                value = ell*count-len(pairs)*ell**2-best
                assert value < a or (value == a and (not force or ways>1)), (
                    g,count,ell,best,ways,value,a,force)
            return
        for size in range(limit+1):
            out = {}
            for t in range(size+1):
                perm = shifts[i][t]
                inc = t*(size-t)
                for z,(best,ways) in reachable.items():
                    w = perm[z]
                    score = best+inc
                    prior,mult = out.get(w,(-1,0))
                    if score > prior:
                        out[w] = (score,ways)
                    elif score == prior:
                        out[w] = (score,ways+mult)
            walk(i+1,count+size,out)

    walk(0,0,{0:(0,1)})
    assert rows == (limit+1)**len(pairs)
    return rows,states


def complete_rows(g,limit):
    """Check (11) on every attainable target by exact maximization.
    Track the largest w among all maximizers and count ties."""
    points = list(product(*(range(a) for a in g)))
    ix = {x:i for i,x in enumerate(points)}
    rows = points[1:]
    shifts = [[[ix[tuple((a+r*b)%t for a,b,t in zip(x,y,g))] for x in points]
               for r in range(limit+1)] for y in rows]
    count = cases = 0

    def rec(i,z,reach):
        nonlocal count,cases
        if i == len(rows):
            cases += len(reach)
            count += 1
            for score,mult,w in reach.values():
                assert w <= z+int(mult>1), (g,z,score,mult,w)
            return
        for n in range(limit+1):
            out = {}
            for r in range(n+1):
                perm = shifts[i][r]
                add = r*(n-r)
                inc = max(0,abs(n-2*r)-1)
                for x,(score,mult,w) in reach.items():
                    u = perm[x]
                    old,ways,prev = out.get(u,(-1,0,0))
                    if score+add > old:
                        out[u] = (score+add,mult,w+inc)
                    elif score+add == old:
                        out[u] = (old,ways+mult,max(w+inc,prev))
            rec(i+1,z+(n==0),out)
    rec(0,0,{0:(0,1,0)})
    assert count == (limit+1)**len(rows)
    return count,cases


def odd_rows():
    tested = 0
    for p in (3,5,7,11,13,17,19,23):
        # Negating any set of positions permutes the two parity supports
        # and translates both by the same amount. Check both.
        for mask in range(1,1 << (p//2)):
            b = mask.bit_count()
            L = b*(b-1)//2
            if L >= p:
                continue
            even,odd = {0},set()
            for j in range(p//2):
                if mask >> j & 1:
                    even,odd = (even | {(x+j+1)%p for x in odd},
                                odd | {(x+j+1)%p for x in even})
            assert min(len(even),len(odd)) >= L+1
            tested += 1
    print('Signed rows tested in both parities:',tested)



def main():
    p = argparse.ArgumentParser()
    p.add_argument('--table',type=Path,default=Path(__file__).with_name('projection.json'))
    p.add_argument('--first',type=int,default=324)
    p.add_argument('--last',type=int,default=4557)
    args = p.parse_args()
    data = json.loads(args.table.read_text())
    discrepancy()
    table(data,args.first,args.last)
    odd_rows()
    mutations(data,args.first,args.last)
    checks = [direct(g,12 if h<=9 else 7) for h in range(1,13) for g in types(h)]
    print('Quotients through 12:',len(checks),'types,',sum(x for x,y in checks),
          'profiles,',sum(y for x,y in checks),'targets at seven slopes')
    limits = [0,0,22,22,15,12,9,6,4,3]
    extra = [complete_rows(g,limits[h]) for h in range(1,10) for g in types(h)]
    print('All nonzero rows through order nine:',len(extra),'types,',
          sum(x for x,y in extra),'profiles,',sum(y for x,y in extra),'targets')


if __name__=='__main__':
    main()
