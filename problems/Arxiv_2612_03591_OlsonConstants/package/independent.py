"""Zero-shared-code audit of the finite data. Only the standard library.
The direct DFS lists every actual zero-sum free subset up to --direct.
For larger orders re-run the separate exhaustive solver for the upper bounds.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from itertools import product, zip_longest
import json
from math import prod
from pathlib import Path

BASE = Path(__file__).resolve().parent


def partitions(z, limit):
    if not z:
        yield ()
    for y in range(1, min(limit, z)+1):
        for tail in partitions(z-y, y):
            yield (y,) + tail


def decompositions(n):
    # Independently choose an integer partition for each primary component.
    m, components = n, []
    d = 2
    while m > 1:
        e = 0
        while m % d == 0:
            e += 1
            m //= d
        if e:
            components.append([tuple(d**i for i in t) for t in partitions(e, e)])
        d += 1
    result = []
    for primary in product(*components):
        f = tuple(reversed([prod(column) for column in zip_longest(*primary, fillvalue=1)]))
        assert prod(f) == n and all(b % a == 0 for a,b in zip(f,f[1:]))
        result.append(f)
    assert len(result) == len(set(result))
    return sorted(result)


def points(g):
    return [p[::-1] for p in product(*(range(d) for d in reversed(g)))]


def check_witness(group, indices):
    # Keep the set of nonempty sums as tuples, adding one weight at a time.
    v = points(group)
    assert type(indices) is list and len(set(indices)) == len(indices)
    sums = set()
    for i in indices:
        assert type(i) is int and 1 <= i < len(v)
        more = {tuple((a+b) % c for a,b,c in zip(v[i],t,group)) for t in sums}
        more.add(v[i])
        assert v[0] not in more, (group,indices,i)
        sums.update(more)
    return len(sums)


def direct(group):
    """All free sets in increasing order of element ID. No group symmetries,
    sign choices, profile assumptions, lower witnesses or cutoff size."""
    v = points(group)
    index = {p:i for i,p in enumerate(v)}
    n = len(v)
    # Mask bit t iff t is the negative sum of some subset, including empty.
    # Encode the permutation t -> t-x by left and right shifts on disjoint masks.
    translate = []
    for x in v:
        shifts = defaultdict(int)
        for j,y in enumerate(v):
            target = tuple((a-b) % c for a,b,c in zip(y,x,group))
            shifts[index[target]-j] |= 1 << j
        left = [(d,m) for d,m in shifts.items() if d>=0]
        right = [(-d,m) for d,m in shifts.items() if d<0]
        translate.append((left,right))
    minima = [n]*(n+1)
    counts = [0]*(n+1)

    def visit(remaining, forbidden, length):
        counts[length] += 1
        w = forbidden.bit_count() - 1
        if w < minima[length]:
            minima[length] = w
        remaining &= ~forbidden
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            left,right = translate[bit.bit_length()-1]
            new = forbidden
            for d,m in left:
                new |= (forbidden & m) << d
            for d,m in right:
                new |= (forbidden & m) >> d
            visit(remaining,new,length+1)

    visit((1<<n)-1,1,0)
    first = counts.index(0)
    assert all(x == 0 for x in counts[first:])
    return minima[1:first],counts[:first]


def read(path):
    def unique(pairs):
        assert len(dict(pairs)) == len(pairs)
        return dict(pairs)
    def no_float(s):
        raise ValueError(s)
    return [json.loads(l,object_pairs_hook=unique,parse_float=no_float,
                       parse_constant=no_float) for l in path.read_text().splitlines()]


def capacity(n):
    if n <= 5:
        return (0,0,1,1,2,2)[n]
    t = 1
    while (t+1)**2 < 2*n:
        t += 1
    if n % 2 == 0 or t*(t+1) <= 2*n+2:
        return t
    # T_t-3 occurs with a filled kernel of size five.
    if t % 5 == 2 and t*(t+1) == 2*n+6:
        return t
    return t-1


def validate(rows,expected):
    # This part checks completeness, cutoffs, methods and witnesses.
    # A positive trial counter alone cannot certify nonexistence.
    assert len(rows) == len(expected)
    for r,g in zip(rows,expected,strict=True):
        n = prod(g)
        assert type(r['n']) is int and r['n'] == n and r['g'] == list(g)
        assert all(type(x) is int for x in r['g'])
        k,meth = r['k'],r['method']
        assert type(k) is int
        keys = {'g','k','n','method'}
        t = capacity(n)
        assert t**2 < 2*n
        if len(g) < 2:
            keys.add('lower')
            assert len(r['lower']) == t
            check_witness(g,r['lower'])
        else:
            if n % 2 == 1 and t*(t+1) > 2*n+2:
                t -= 1
        assert k == t+1,(r,t)
        if n <= 5:
            assert meth == 'small'
        elif meth == 'p-group':
            primes = [d for d in range(2,g[0]+1) if all(d % j for j in range(2,d))]
            assert any(n in {p**i for i in range(1,n.bit_length()+1)} for p in primes)
            assert sum(g)-len(g) < k
        else:
            keys.add('trials')
            assert meth == 'search' and type(r['trials']) is int and r['trials']>0
        assert set(r) == keys


def archive():
    old = {}
    checked = 0
    for name in ['census','supplementary_witnesses','wide_check','cross_test','noncyclic']:
        data = read(BASE/(name+'.jsonl'))
        seen = set()
        for r in data:
            g = tuple(r['factors'])
            assert g not in seen and g in decompositions(r['order'])
            seen.add(g)
            w = r.get('witness',r.get('lower'))
            check_witness(g,w)
            assert len(w) <= capacity(r['order'])
            if 'maximum' in r:
                assert r['maximum'] == len(w)
            if name == 'census':
                old[g] = r
            elif g in old:
                assert len(w) <= old[g]['maximum']
            checked += 1
        if name in ('census','supplementary_witnesses','noncyclic'):
            a,b = {'census':(1,128),'supplementary_witnesses':(6,128),'noncyclic':(129,192)}[name]
            expect = {g for i in range(a,b+1) for g in decompositions(i)
                      if name!='noncyclic' or len(g)>1}
            if name == 'noncyclic':
                assert expect - seen == {(2,2,2,2,2,6),(2,2,2,2,12)}
                assert not seen - expect
            else:
                assert expect == seen
    print('Verified',checked,'archived lower witnesses and the two legacy omissions')
    return old


def audit_maxima(rows):
    current = {tuple(r['g']):r for r in rows}
    binary = read(BASE/'binary.jsonl')
    specialized = {}
    shapes = set(product(range(7),[3,5,12]))
    shapes = {(r,q) for r,q in shapes if 2**r*q<=192}
    for row in binary:
        r,q = row['r'],row['q']
        assert (r,q) in shapes
        shapes.remove((r,q))
        g = tuple(row['g'])
        assert prod(g)==row['n']==q*2**r
        # The primary components of the claimed invariant factors must match.
        assert g in decompositions(row['n'])
        assert sum(d%2==0 for d in g)==r+int(q%2==0)
        assert g[-1] == (2*q if q%2 and r else q)
        assert row['maximum']==len(row['witness'])
        check_witness(g,row['witness'])
        assert row['trials']>=row['nodes']>0
        specialized[g]=row
    assert not shapes and len(specialized)==18
    records=read(BASE/'maxima.jsonl')
    expect = [g for n in range(1,193) for g in decompositions(n)]
    assert [tuple(j['g']) for j in records]==expect
    maxima={}
    for row in records:
        n,g,d,method = row['n'],tuple(row['g']),row['maximum'],row['method']
        assert n==prod(g) and d==len(row['witness']) and d*d<2*n
        check_witness(g,row['witness'])
        assert g in current and d<current[g]['k']
        assert d<=capacity(n) and (len(g)>1 or d==capacity(n))
        if method=='orders':
            assert d+1==current[g]['k']
        elif method=='p-group':
            assert n in {2**i for i in range(1,8)}|{3**i for i in range(1,5)}|{25,125,49,121,169}
            assert sum(g)-len(g)<=d
        elif method=='binary':
            assert specialized[g]['maximum']==d
        else:
            assert method=='refine' and d+1<current[g]['k']
            assert type(row['trials']) is int and row['trials']>0
        maxima[g]=d
    for g,r in specialized.items():
        assert r['maximum']==maxima[g]
    for name in ('census','noncyclic'):
        for r in read(BASE/(name+'.jsonl')):
            assert r['maximum']==maxima[tuple(r['factors'])]
    # Avoid comparing two files with the same truncation or missing group.
    assert len(maxima)==372
    print('Checked',len(maxima),'maximum records including',len(specialized),'binary products')
    print('Noncyclic deficits from cyclic maxima',dict(sorted(Counter(
        maxima[(prod(g),)]-d for g,d in maxima.items() if len(g)>1).items())))
    return maxima


def audit_kernels():
    # Exhaust the saturated candidates remaining after the elementary proof
    # for the parity cases (including the first excluded sizes as controls).
    from itertools import combinations
    tested = 0
    accepted = set()
    for n in range(1,13):
        for g in decompositions(n):
            for candidate in combinations(range(1,n),n//2):
                tested+=1
                try:
                    s=check_witness(g,list(candidate))
                except AssertionError:
                    continue
                accepted.add(n)
                if n in (2,4,6,7,9):
                    assert s+1==n
    assert accepted=={1,2,3,4,5,6,7,9}
    for length in range(1,16):
        # Check the elementary endpoint intervals at prime fibre sizes.
        if length not in (3,5):
            continue
        for size in range(1,length):
            assert {sum(t)%length for t in combinations(range(length),size)}==set(range(length))
    counts = Counter(sum(t) for size in range(5) for t in combinations(range(1,5),size))
    assert set(counts)==set(range(11)) and all(counts[x]>=2 for x in range(3,8))
    assert min(sum(a+b==j for a,b in combinations(range(1,21),2))
               for j in range(9,34))==4
    print('Checked',tested,'half-size sets in all group types through order 12 and the short intervals')



def mutations(rows,expected):
    assert len(rows)>12
    bad = []
    for transform in range(8):
        altered = deepcopy(rows)
        j = next(i for i,r in enumerate(altered) if r['g'] == [7])
        if transform == 0:
            altered.pop()
        if transform == 1:
            altered[4] = altered[3]
        if transform == 2:
            altered[j]['k'] += 1
        if transform == 3:
            altered[j]['lower'] = [1,2,4]
        if transform == 4:
            altered[j]['lower'] = [1,2,2]
        if transform == 5:
            altered[j]['trials'] = 0
        if transform == 6:
            altered[j].pop('trials')
            altered[j]['method'] = 'p-group'
        if transform == 7:
            altered[j]['n'] = 8
        try:
            validate(altered,expected)
        except AssertionError:
            bad.append(transform)
    assert len(bad) == 8
    print('Rejected all eight in-memory mutations')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--data',type=Path,default=BASE/'orders.jsonl')
    ap.add_argument('--last',type=int,required=True)
    ap.add_argument('--direct',type=int,default=48)
    args = ap.parse_args()
    assert 7 <= args.direct <= min(128,args.last)
    rows = read(args.data)
    expected = [g for n in range(1,args.last+1) for g in decompositions(n)]
    validate(rows,expected)
    print(len(rows),'types through',args.last,'methods',dict(Counter(r['method'] for r in rows)))
    print(sum(r.get('trials',0) for r in rows),'reported extension trials')
    mutations(rows,expected)
    old = archive()
    audit_kernels()
    if args.last>=192:
        audit_maxima(rows)
    total = cases = 0
    for r,g in zip(rows,expected,strict=True):
        if r['n']>args.direct:
            break
        minima,counts = direct(g)
        assert len(minima)==old[g]['maximum']<r['k'],(g,minima,r)
        if len(g)<2:
            assert len(minima) == len(r['lower'])
        archived = old[g]['min_nonempty']
        assert minima[:len(archived)] == archived,(g,minima,archived)
        if r['method']=='search':
            for i,s in enumerate(minima,1):
                assert s >= i*i//2 + (i not in {4,7}), (g,i,s)
        total += sum(counts)
        cases += 1
    print('Direct enumeration through',args.direct,'verified',cases,'maxima over',
          total,'free sets including empty sets')


if __name__ == '__main__':
    main()
