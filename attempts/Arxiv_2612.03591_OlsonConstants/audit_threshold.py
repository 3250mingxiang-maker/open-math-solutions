"""Standalone verifier of the finite large-order argument.

This program imports no file from the attempt. It reconstructs the support
bounds, checks the Fourier witnesses as fractions, independently looks for
sufficient intervals in every certified rectangle, and verifies the deletion
paths and several negative tests. The finite groups providing the inputs for
orders 1..128 are checked separately by replay.py.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import json
from bisect import bisect_right
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path

CUTOFF = 96
CROSSOVER = 172
DENS = [0,100,200,300,400,450,500]


def ceil(x,d):
    return -(-x//d)


def invol_limit(m,B):
    possible = [i for i in range(min(m,B.bit_length())+1) if (m+1-i)<<i <= B]
    return max(possible)


def min_support(j):
    return (1,2,4,6,9,14,20,25)[j] if j < 8 else j*j//2+2


def loss(b, x, v):
    assert 2 <= v < x and 2*x <= 3*v and b >= 2
    k = max(0, ceil(2*b-x,v))
    d = 1+k*x+k*(k-1)*v//2
    if d <= (k+1)*b:
        current = ceil(b*b,2*b*(k+1)-d)
    else:
        current = ceil(d,(k+1)**2)
    bound = min(current,ceil(d+x+k*v,(k+2)**2))
    if 2*b <= x:
        direct = ceil(b*(x-b),x-1)
        bound = max(bound,min(direct,ceil(x+1,4)))
    return bound


def data():
    lower = [1,2,4]
    maximum = [0,0,1]
    for z in range(3,1001):
        # For each size z retain the first possible stopping cost.
        spent = 0
        budget = z*(z+1)//2
        i = invol_limit(z,budget)
        costs = [budget+1]
        for j in reversed(range(2,z+1)):
            costs.append(spent+lower[j-1]*2)
            s = 1+2*j-min(i,j)
            growth = max(ceil(2*s,3),2*(j-maximum[j-1])-min(i,j))
            side = 2 if j == z else min(lower[j]-2,spent+2)
            spent += loss(side,s,growth)
        lower.append(max(lower[-1]+1,min(min(costs),spent+2)))
        maximum.append(max(r for r in range(z//2+1)
                           if lower[r] <= z and (z > 128 or min_support(r) <= z)))
    assert all(5*(n-1) >= j*j for j,n in enumerate(lower))
    assert all(4*lower[j] > j*(j+1) for j in range(96,1001))
    assert maximum == sorted(maximum)
    return lower,maximum


Y,CAP = data()


def capacity(h):
    if h <= 1000:
        return CAP[h]
    assert h < Y[-1]
    return min(h//2,bisect_right(Y,h)-1)


def kernel_sums(h,r):
    return max(Y[r],min_support(r)) if h <= 128 else Y[r]


@lru_cache(None)
def check_deficit(g,b,D):
    """Lower-bound each of the r+1 summands separately for every mesh cell."""
    assert 900 <= b <= 1000 and b < g <= 1800 and D >= 0
    for j in range(b,2*b+1):
        P = j*6
        T = max(0,(2*b-j-1)*6)
        target = 12*g
        assert 1000*(target-P-T) <= D*target
        for kind in (1,2):
            # Either the T+T bound holds in a fibre of index two,
            # or the mixed sum meets three disjoint translates of T.
            twice = min(6*g,T*3//2) if kind == 1 else T
            mixed = max(T+twice if kind == 1 else 3*T,
                        max(P,2*P//3+T),
                        min(P+T//2,max(4*T,P),9*g))
            slope = 2*P//3
            for r in range(2,7):
                last = min(target,max(mixed+(r-2)*slope,r*slope+P//3))
                interior = sum(min(target,mixed+i*slope) for i in range(r-1))
                assert (target*r-last-interior-twice)*1000 <= D*target
            assert last == target and mixed+5*slope >= target


def spectrum(record):
    g0,beta,eta,rate,D0,values = record
    assert 0 < eta <= rate < g0
    check_deficit(g0,beta,D0)
    assert len(values) == len(DENS)-1
    g,l,d = F(g0,1000),F(rate,1000),F(D0,1000)
    for index,(e0,steps) in enumerate(values):
        e = F(e0,100000)
        assert 0 < e < 1 and steps
        t = 0
        for a0,z0 in steps:
            a,z = F(a0,1000),F(z0,100)
            assert 0 < z <= 1 and 0 < a <= 1 and e <= F(26,100)*a
            if not t:
                M = F(2*eta,3000)/l*(z**3-F(3,2)*e*z**2)
            else:
                u = max(F(0),z-t)
                M = 2*g/(3*l)*(z**3-u**3-F(3,2)*e*((2*d+1)*z**2+u**2))
            for density in DENS[index:index+2]:
                x = F(density,1000)
                assert x*(M-a*a*(1-x)) >= (z-1+x)**2
            t = min(F(1),F((155*a)//1,100))
            assert 0 < t <= F(155,100)*a
        assert g*(2*t-t*t-e*(2*d+2-t)) > l
    return tuple(record[:4]),[v[0] for v in values]


def load_rates(records):
    verified = {}
    for record in records:
        key,row = spectrum(record)
        assert key not in verified
        verified[key] = row
    assert (1300,950,700,1175) in verified
    for a,e in zip(DENS,verified[1300,950,700,1175]):
        # b >= .023 m^2, n >= .49 m^2 and c <= .95 m.
        assert max(F(23,1000),F(49*a,100000))*1000*F(e,100000) >= F(1175*95,100000)
    rates = defaultdict(list)
    for (g,b,u,l),row in verified.items():
        rates[g,b,u].append((l,row))
    return {k:sorted(v,reverse=True) for k,v in rates.items()}


def mass(t,h):
    q,r = divmod(t,h)
    return (q+1)*(q*h+2*r)//2


@lru_cache(maxsize=100000)
def widen(n,h,L,goal):
    """Use the largest individually certified next distance. Search top down,
    using the disjoint translated level sets in each block as the criterion."""
    width = 1
    for used in range(n//2+1):
        if width >= goal:
            return used,width
        for distance in range(width,0,-1):
            blocks, rem = divmod(L,width+distance)
            allowed = distance*blocks + min(rem,distance)
            if n-2*used > allowed*h:
                width += distance
                break
        else:
            return None
    return None


def same_level(n,h,l,g):
    """Guaranteed kernel cardinality after each number of choices."""
    taken = 0
    while True:
        yield taken,g
        if g >= h or n-2*taken <= h*l//2:
            return
        taken += 1
        g = h-(h-g)**2//h


def switch_excess(s,span,h,L,tight):
    weight = s*L+1-span
    if tight:
        # Pack the s larger positions, then all 2s positions separately.
        larger = sum(L-j//h for j in range(s))
        total = sum(L-j//h for j in range(2*s))
        weight = min(larger+1-span,(total-(span-1))//2)
    return weight


def before_swaps(n,h,L,g,tight=False):
    value = mass(n,h)
    for j,f in same_level(n,h,L,g):
        copies = h-f+2
        if ceil(n-2*j,L) >= copies:
            result = widen(n-2*j-copies,h,L,L)
            if result:
                s,span = result
                b = (j+1)*L+switch_excess(s,span,h,L,tight)
                if copies == 2 or 2*(b+(copies-2)*L) <= value:
                    yield b


def after_swaps(n,h,L,t,goal,g,value,tight=False):
    length = L+1-t
    result = widen(n,h,length,goal)
    if not result:
        return
    r,span = result
    left = n-2*r
    offset = switch_excess(r,span,h,L,tight)
    excess = value//2-offset
    if h == 1 and left >= 4 and left*(left-1) > 4*length-6:
        yield offset+2*L-1
    if 2*left-length*h-h >= 4 and (L+t)*(2*h-1) <= excess:
        yield offset+L+t
    if length > 1:
        high_pair = ceil(left,length)
        high_pair += ceil(left-high_pair,length-1)
        if high_pair >= h+4 or (high_pair >= h+2 and excess >= h*L):
            yield offset+2*L-1
    if ceil(left,length) >= h//2+4 and excess >= (h//2+1)*L:
        yield offset+3*L
    for j,pop in same_level(left,h,length,g):
        count = ceil(left-2*j,length)
        if count+pop >= h+3 or (count+pop >= h+2 and (j+h+1-pop)*L <= excess):
            yield offset+(j+1)*L


def bridge(h,n,L,g,B,all_centres=False):
    """A graph of intervals reachable from the central covered interval."""
    surplus = 2*n-h*L
    count = (surplus-2*h-4)//2+1
    if count >= 1 and L+mass(count,h)+1 >= B:
        B = min(B,L+2-(surplus-4)//h)

    gap = L+1-ceil(n,h)
    diagonal = 1
    while h % (2*diagonal) == 0:
        diagonal *= 2
    edges = []
    # An interval centred above B may still extend below B.
    limit = 12 if all_centres else min((B-1)//(L+1),12)
    for count in range(1,limit+1):
        center = (L+1)*count
        for extra in range(0,min(n//2,14)+1):
            radius = 0
            for i in range(count):
                rem = surplus-2*extra-4*i
                charge = diagonal+1
                if i == count-1:
                    charge = min((h+2)//g+1,diagonal+(3 if g == 1 else 1))
                if rem < charge:
                    break
                radius += (rem-charge)//h
            else:
                if extra == 0 or 2*radius+1 >= gap:
                    hi = center+radius+mass(n,h)-mass(n-extra,h)
                    edges.append((center-radius,hi))
    for lo,hi in sorted(edges,reverse=True):
        if hi+1 >= B:
            B = min(B,lo)
    return B


@lru_cache(maxsize=50000)
def initial(n,h,L,g,light,tight=False):
    # Compute how many reserved positions are possible by direct summation.
    r = 0
    value = 0
    while value+r//h+1 < L:
        value += r//h+1
        r += 1
    assert r < n and mass(n,h) >= L
    split = h*(L+4)+7 <= 2*(n-r)
    if light and split:
        return 2*L-1
    candidates = [*before_swaps(n,h,L,g,tight),*after_swaps(n,h,L,1,L,g,mass(n,h),tight)]
    if split:
        candidates.append(2*L-1)
    if light:
        return min(candidates) if candidates else None
    guaranteed = []
    for t in range(1,L+1):
        size = min(h*t-1,r)
        if t*(size+1) < L or h*(L-t+1) < n-size:
            continue
        value = mass(size,h)+mass(n-size,h)+(t-1)*(n-size)
        value = max(mass(n,h),value)
        bs = list(candidates)
        surplus = 2*(n-size)-h*(L+1-t)
        if surplus >= 2*((t//2+1)*h+4)+h-1:
            bs.append(2*L-1)
        bs.extend(after_swaps(n-size,h,L,t,t,g,value,tight))
        if not bs:
            return None
        guaranteed.append(min(bs))
    return max(guaranteed)


@lru_cache(maxsize=16384)
def improve(h,g,R,J):
    # Each entry gives an inclusive run which remains double covered even
    # after charging all omissions through the selected cutoff.
    best = 10**8
    smallest = mass((R-1)*h+1,h)
    for cutoff in range(2,min(R,151)):
        holes = J//(R-cutoff)
        if h*cutoff <= holes:
            continue
        # For the long case, use the distinct-height-pair criterion.
        j = 1+2*ceil(holes+2,h)
        limit = 2*j-2+holes//h
        guaranteed = mass(cutoff*h-holes,h)
        if limit < cutoff and h*limit*(limit+1) <= smallest:
            width = (limit+1-j)*2+1
            if width+guaranteed-mass(h*limit,h) >= R+J:
                best = min(best,j)
        if cutoff > 47:
            continue
        # Recompute full-level representation counts by summing over
        # unordered height pairs, then charge the missing elements.
        for s in range(1,1+min(cutoff,23)):
            length = max(s+1+holes//h,R+J-guaranteed+mass(h*s,h))
            if length > 2*s:
                continue
            run = 0
            for v in range(1,2*s+1):
                pairs = max(0,(v-1)//2-max(0,v-s-1))
                count = pairs*g*h+(g if v <= s else 0)
                if v%2 == 0:
                    count += ceil(g*h-min(h,(h & -h)*g),2)
                run = run+1 if count >= 2+g*holes else 0
                if run >= length and h*s*(s+1) <= smallest+2*v:
                    best = min(best,v+1-run)
                    if best == 1:
                        return best
                    break
                if v-run+1 >= best:
                    break
    return best


@lru_cache(maxsize=65536)
def endpoints(k,h,B):
    for offset,parity,constant in [(1,0,2),(0,1,-4)]:
        if parity and not h%2:
            continue
        for a in range(capacity(h),-1,-1):
            assert 2*a <= h and a < k
            current = B
            round_slack = (k*(parity+2*a-h)+constant+a*(h-a))//(2*h)
            if 2*B-2+offset+round_slack < 0:
                break
            R = ceil(k-a,h)
            while True:
                diff = 2*current-2+offset+round_slack
                if diff < 0:
                    break
                if 2*a >= h-1:
                    assert h in (1,2,3,4,5,6,7,9) and k >= 20
                    full = False
                    for m in range(R-1,0,-1):
                        omitted = diff//(R-m)
                        if h == 1:
                            full = omitted == 0 and m >= 4 and mass(m,1)-5 >= R+diff
                        elif h in (3,5):
                            full = (diff < R-1 and omitted < h and
                                    mass(h*m-omitted,h) >= R+diff+1)
                        else:
                            full = omitted <= h-2 and mass(h*m-omitted,h) >= R+diff
                        if full:
                            break
                    if full:
                        break
                replacement = improve(h,kernel_sums(h,a),R,diff)
                if replacement >= current:
                    return False
                current = replacement
    return True


def rectangle(c,k,h,L,omega,light):
    mx = capacity(h)
    start = max(0,c-h*L)
    if start > mx:
        return
    bound = (omega+(h-2*mx)*c-mx*(h-mx)+2*h)//(4*h)

    def holds(n,g):
        B = initial(n,h,L,g,light)
        if not B:
            return False
        if B <= bound and endpoints(k,h,B):
            return True
        B = bridge(h,n,L,g,B)
        return 1 <= B <= bound and endpoints(k,h,B)

    if holds(c-mx,1 if light else kernel_sums(h,start)):
        return
    for e in range(start,mx+1):
        assert holds(c-e,kernel_sums(h,e)),(c,k,h,L,omega,e)


def geometry(geo):
    assert set(geo) == {str(x) for x in range(25,171)}
    count = 0
    for c in range(25,750):
        jobs = []
        if c <= 170:
            assert geo[str(c)]
            for g,cost in geo[str(c)]:
                assert 1000 < g <= 1800 and 0 <= cost
                jobs.append((g,cost,max(c,96),False))
        if c >= 97:
            jobs.append((1300,14*c+1024,max(c,172),True))
        for gamma,budget,k,light in jobs:
            bound = ceil(gamma*c,1000)-1
            for h in range(1,bound+1):
                rectangle(c,k,h,bound//h,budget,light)
                count += 1
    print('Independently checked',count,'kernel/rectangle cases',flush=True)


def chain(k, B, rank, y, geo, rates, wide=False):
    """Reconstruct one greedy path. No generation failure is skipped."""
    step_size = 1 if wide else (1 << rank)
    remaining = B-B%step_size
    initial_budget = remaining
    minimum_room = None
    j = k
    while j >= (97 if wide else rank+1):
        past = initial_budget-remaining
        cur = y[j] if j < k else Y[k]
        if not wide:
            cur = max(cur,step_size*(j-rank+1))
        if remaining < cur:
            return j
        assert j > rank+1 and remaining < 2*y[j-1],(k,j,rank,remaining)
        small = min(past+step_size*2,cur-step_size*2)
        dirs = 2*j+1-min(j,rank)
        slope = max(ceil(2*dirs,3),dirs-1-2*capacity(j-1))
        drop = loss(small,dirs,slope)
        if 25 <= j < k and small > 5*j:
            choices = [(1300,14*j+1024)] if wide else reversed(geo[str(j)])
            for g,om in choices:
                if 2*remaining+om >= j*j:
                    if minimum_room <= om or (k < CUTOFF and 2*initial_budget+om >= k*k):
                        continue
                for a,e in ((1000,710),(950,700)):
                    if dirs*500 < j*a or slope*500 < j*e:
                        continue
                    for rate,vector in rates.get((g,a,e),[]):
                        min_order = max(Y[k],past+cur)
                        if all(max(1000*small,r*min_order)*ep >= 100000*j*rate
                               for r,ep in zip(DENS,vector)):
                            drop = max(drop,(rate*j)//1000+1)
                            break
                    break
                break
        spare = (j-1)**2-remaining
        minimum_room = spare if minimum_room is None else min(minimum_room,spare)
        remaining -= ceil(drop,step_size)*step_size
        j -= 1
    raise AssertionError(('unfinished path',k,j,rank,B))


def paths(cert,rates):
    geo = cert['geometry']
    assert len(cert['stops']) == 8 and len(cert['inputs']) == 7
    for rank,y0 in enumerate(cert['inputs']):
        q = 2**rank
        assert len(y0) == CUTOFF and y0[:rank+2] == [0]*rank+[q,2*q]
        y = y0[:rank+2]
        for j in range(rank+2,CUTOFF):
            wanted = y0[j]
            assert wanted%q == 0 and wanted >= y[j-1]+q
            easy = max(y[j-1]+q,ceil(Y[j],q)*q)
            if wanted > easy:
                assert wanted-q <= j*j//2+1
                chain(j,wanted-1,rank,y,geo,rates)
            y.append(wanted)
        stops = []
        for k in range(CUTOFF,CROSSOVER):
            bound = k*(k+1)//2-2 if not rank else k*k//2+1
            assert invol_limit(k,k*(k+1)//2-2) <= 6
            trivial = max(y[k-1]+q,ceil(Y[k],q)*q)
            c = k if trivial > bound else chain(k,bound,rank,y,geo,rates)
            stops.append(c)
            y.append(max(trivial,q*ceil(k*k//2+2,q)))
        assert stops == cert['stops'][rank]
    y = [j*j//2+2 for j in range(1000)]
    stops = []
    for k in range(CROSSOVER,1000):
        bound = k*(k+1)//2-2
        stops.append(chain(k,bound,invol_limit(k,bound),y,geo,rates,True))
    assert stops == cert['stops'][7]


def reject(f,*args):
    try:
        f(*args)
    except (AssertionError,KeyError,ValueError):
        return 1
    raise AssertionError('failed to reject a mutated certificate')


def mutations(cert,rates):
    bad = deepcopy(cert['spectra'][0])
    bad[-1][0][1][0][0] = 1000  # impossible Fourier bound on this row
    n = reject(spectrum,bad)
    bad = deepcopy(cert['spectra'][0])
    bad[4] = 0
    n += reject(spectrum,bad)
    bad = deepcopy(cert['spectra'][0])
    bad[-1].pop()
    n += reject(spectrum,bad)
    bad = cert['geometry'].copy()
    del bad['168']
    n += reject(geometry,bad)
    bad = deepcopy(cert)
    bad['inputs'][0][11] = 1000000
    n += reject(paths,bad,rates)
    bad = deepcopy(cert)
    bad['stops'][0][0] += 1
    n += reject(paths,bad,rates)
    n += reject(rectangle,100,100,1,150,0,False)
    n += reject(paths,cert,{})
    return n


def exact(x):
    if isinstance(x,dict):
        return all(type(k) is str and exact(v) for k,v in x.items())
    if isinstance(x,list):
        return all(map(exact,x))
    return type(x) is int


def main():
    source = Path(__file__).with_name('certificate.json')
    cert = json.loads(source.read_text())
    assert set(cert) == {'base','stops','inputs','spectra','geometry'}
    assert all(exact(v) for k,v in cert.items() if k != 'base')
    assert sha256(','.join(map(str,Y)).encode()).hexdigest() == cert['base']
    rates = load_rates(cert['spectra'])
    print('Fraction checks:',len(cert['spectra']),'Fourier rows',flush=True)
    paths(cert,rates)
    print('Verified all paths and rejected',mutations(cert,rates),'mutations',flush=True)
    geometry(cert['geometry'])
    print('Independent arithmetic replay passed')


if __name__ == '__main__':
    main()
