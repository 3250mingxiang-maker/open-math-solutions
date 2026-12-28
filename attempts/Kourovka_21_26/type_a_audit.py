"""Independent arithmetic replay for type A. No submission modules are loaded.

Trial division instead of primality certificates. The lifted Sylow populations
are recovered from permutation cycle inventories, without the support recursion.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as R
from functools import cache
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import json
from sympy.utilities.iterables import partitions


@cache
def fac(x):
    assert x > 0
    f = {}
    a = 2
    while a*a <= x:
        power = 1
        while x%a == 0:
            power *= a
            x //= a
        if power > 1:
            f[a] = power
        a += 1 if a == 2 else 2
    if x > 1:
        f[x] = x
    return f


def qset(k):
    for q in range(2,1<<k):
        if len(fac(q)) != 1:
            continue
        p, = fac(q)
        a = 1
        while p**a < q:
            a += 1
        assert p**a == q
        yield p,a,q


def majorants(n,k):
    Q = 1<<k
    a = Q+1
    h = n//2
    dim = n*n-1
    # Keep the contributions in units of the projective dimension power.
    M2 = (4*a*a)**(n-1)
    ret = R(Q-1,Q)**(n-1)*R((Q-1)**(n-h-1)-3*n,(Q-1)**(n-h-1))
    inner1 = (2*n*a)**2*Q**(dim-2*n+2)
    inner2 = M2*n*Q**(dim-(6 if n == 3 else 4*n-8))
    C = R(a**n*(Q-1),Q**n*(Q-2))
    ded = 3*k*n*C*(inner1+inner2)
    if n == 4:
        ded += 6*n*(M2*Q**6+16*a*a*Q**10)
    else:
        ded += 6*n*M2*Q**(2*h*h+h)
    if n == 3:
        ded += 2*n*M2*(Q**3+k*Q**2)
    else:
        ded += 2*n*k*M2*Q**((dim+2)//3)
    e = isqrt(Q)
    ded += 4*n*(R(16*(e+1)**2*Q,e*e)**(n-1))*Q**((dim+1)//2)
    ded += 24*n*k*Q**(dim-n+1)
    return ret-ded/Q**dim


@cache
def perm(p,n):
    """Number of permutations having a specified number of p-cycles.
    Split off just one maximal tree, then handle any remainder separately.
    """
    if n < p:
        return {0:1}
    a = 1
    while a*p <= n:
        a *= p
    answer = {0:1}
    factors = ([perm(p,n-a),perm(p,a)] if a < n else [perm(p,a//p)]*p)
    for entries in factors:
        temp = Counter()
        for i,x in answer.items():
            for j,y in entries.items():
                temp[i+j] += x*y
        answer = temp
    if a == n:
        # Top generator, independent maps on p-1 children.
        beta = (a//p-1)//(p-1)
        answer[a//p] += (p-1)*(p**beta)**(p-1)
    assert sum(answer.values()) <= p**(n//(p-1))
    return answer


@cache
def groups(n,q,s):
    sylow = Counter()
    for i in range(2,n+1):
        for p,w in fac(q**i-s**i).items():
            sylow[p] = sylow.get(p,1)*w
    return sylow


@cache
def order(n,q,s):
    x = 1
    for i in range(n):
        x *= q**i*(q**(i+1)-s**(i+1))
    return x


def length(p,n,q,s):
    y = 1
    for e in range(1,n+1):
        y = y*q*s % p
        if y == 1:
            return e
    return None


def plane(n,q,s):
    h,odd = divmod(n,2)
    b = fac(q+s)[2]
    poly = Counter()
    for j,m in perm(2,h).items():
        f = h-2*j
        for z in range(f+1):
            for t in range(f-z+1):
                count = m*(4*b)**j*comb(f,z)*comb(f-z,t)*b**z
                for e in range(odd+1):
                    poly[2*(j+t)+z+e] += count
    return poly


def large_codes(n,q,s,r,f):
    M = n*(n-1)//2
    maxcolor = 1
    u = q**M
    # Recompute counts as numbers in one unipotent coset.
    loss = R(0)
    def cost(freq,b):
        ans = b*b*q**(M-(n*n+3)//4)
        for j,w in freq.items():
            if 0 < 2*j < n:
                ans += w*w*q**(M-n*j+j*j)
        return ans
    for p in range(2,n+1):
        if p == r or len(fac(p)) != 1 or p not in fac(p):
            continue
        b = 1
        for i in range(2,n+1):
            z = q**i-s**i
            while z%p == 0:
                b *= p
                z //= p
        if b > 1:
            e = length(p,n,q,s)
            if p == 2 and (q-s)%4:
                freq = plane(n,q,s)
            else:
                m = n//e
                c = p
                while (q**e-s**e)%(c*p) == 0:
                    c *= p
                freq = Counter()
                for j,ways in perm(p,m).items():
                    fixed = m-p*j
                    for k in range(fixed+1):
                        freq[e*((p-1)*j+k)] += ways*c**(j*(p-1))*comb(fixed,k)*(p-1)**k
            loss += R(cost(freq,b),p-1)
        maxcolor = max(maxcolor,b*b*fac(2*f).get(p,1)//fac(gcd(n,q-s)).get(p,1))
        if p == 2:
            loss += b*b*q**((n//2)**2)
        if f%p == 0:
            loss += (1+int(p == 2))*b*b*q**((M+p-1)//p)
    for e in range(2,n+1):
        m = n//e
        qsum = sum(q**j*s**(e-1-j) for j in range(e))
        u0 = qsum
        times = 0
        while u0 > n:
            times += 1
            u0 //= n+1
        if times:
            c = qsum**m
            maxcolor = max(maxcolor,c*c)
            counts = {j*e:comb(m,j)*(qsum-1)**j for j in range(1,m+1)}
            loss += R(times*cost(counts,c),n)
    return 1-(loss+6*maxcolor)/u


def label_partitions(weight,letters):
    for blocks,dist in partitions(weight,m=letters,size=True):
        vec = [x for x in dist for _ in range(dist[x])]
        assert blocks == len(vec) and sum(vec) == weight
        yield vec,comb(letters,blocks)*factorial(blocks)//prod(factorial(t) for t in dist.values())


def diagonal(n,q,s,p):
    """Sum independently over ordered multiplicities modulo translation.
    Work with the index of each centralizer and the number of scalar lifts.
    """
    e = length(p,n,q,s)
    if e is None:
        return
    d,rest = divmod(n,e)
    c = fac(q**e-s**e)[p]
    special = p == 2 and (s*q+1)%4 == 0
    if special:
        inventory = plane(n,q,s)
    colors = p if e == 1 else (p-1)//e
    for w in ([d] if e == 1 else range(1,d+1)):
        for a,ways in label_partitions(w,colors):
            if e == 1 and len(a) == 1:
                continue
            zero = (d-w)*e+rest
            central = order(zero,q,s)*prod(order(t,q**e,s**e) for t in a)
            index = order(n,q,s)//central
            scale = 1
            if e == 1:
                if len(a) == p and min(a) == max(a):
                    scale = p
                    index //= p
                else:
                    ways //= p
            if special:
                count = inventory[min(a)]
            else:
                count = 0
                for j,number in perm(p,d).items():
                    if j and (len(a) < colors or min(a) < j*e):
                        continue
                    k = d-j*p
                    z = number*c**((p-1)*j)
                    for t in a:
                        take = t-e*j
                        z *= comb(k,take)*e**take
                        k -= take
                        if not z:
                            break
                    if z:
                        assert k == (0 if e == 1 else d-w-j)
                        count += z
            assert not count%scale
            exponent = zero*(zero-1)//2+e*sum(t*(t-1)//2 for t in a)
            yield ways*(count//scale)**2, index, exponent
    if e == 1 and not n%p:
        if special:
            b = fac(q+s)[2]
            lifts = sum((4*b)**j*(b+2)**(n//2-2*j)*x for j,x in perm(2,n//2).items())
        else:
            lifts = perm(p,n)[n//p]*c**(n-n//p)
        assert not lifts%p
        idx = order(n,q,s)//(p*order(n//p,q**p,s**p))
        yield (p-1)*(lifts//p)**2, idx, (n//p-1)*n//2

def outside(n,q,s,r,f,p,L):
    h = n//2
    if p == 2:
        if (q-s)%4 == 0:
            c = fac(q-s)[2]
            sym = sum(number*c**(n-j) for j,number in perm(2,n).items())//c
            alt = perm(2,n).get(h,0)*c**(h-1)
        else:
            sym = L
            b = fac(q+s)[2]
            alt = sum(ways*b**j*2**h for j,ways in perm(2,h).items())//2
        sp = q**(h*h)*prod(q**(2*i)-1 for i in range(1,h+1))
        if n%2:
            yield sym*sym,sp,q**(h*h)
        else:
            orth = 2*sp//(q**h*(q**h-1))
            yield sym*sym,orth,q**(h*h-h)
            yield alt*alt,sp,q**(h*h)
    if not f%p:
        v = r**(f//p)
        for t in ((1,-1) if s == 1 and p == 2 else (s,)):
            sol = L
            if p == 2 and s == 1:
                c = fac(q-1)[2]
                d = fac(v+t)[2]
                sol = sum(count*c**j*d**(n-2*j) for j,count in perm(2,n).items())//d
            yield sol*sol,order(n,v,t)//(v-t),v**(n*(n-1)//2)


def estimate(n,q,s,r,f):
    N = n*(n-1)//2
    u = q**N
    group = groups(n,q,s)
    assert prod(group.values())*u*(q-s) == order(n,q,s)
    geom = prod(group.values())*u
    center = gcd(n,q-s)
    S = geom//center
    b = fac(2*f).get(r,1)
    Dr = b*u*u
    zero = (q-1)**(n-1) if s > 0 else (q*q-1)**(n//2)//((q+1)**(1-n%2))
    labels = zero//center
    if r == 2:
        labels -= (q-1)**(n//2)
        if s > 0 and f%2 == 0:
            labels -= (q-1)**(n//2)+(r**(f//2)-1)**(n-1)
    elif b > 1:
        if s > 0:
            labels -= (r**(f//r)-1)**(n-1)
        else:
            labels -= (r**(2*f//r)-1)**(n//2)
    colors = max(0,-(-labels//b))
    assert r==2 or colors>=2
    w = 1
    m = 1
    global_loss = R(0)
    side_loss = R(0)
    for p in sorted((set(group)|set(fac(2*f)))-{r}):
        b0 = group.get(p,1)
        h = b0*fac(2*f).get(p,1)
        w = max(w,h*b0//fac(center).get(p,1))
        m = max(m,h)
        for num,idx,exponent in diagonal(n,q,s,p):
            assert geom%idx == 0
            global_loss += R(num*(geom//idx),(p-1)*center)
            side_loss += R(num*q**exponent,p-1)
        for num,c,a in outside(n,q,s,r,f,p,b0):
            global_loss += num*c
            side_loss += num*a
    margins = {
        "side": 1-(side_loss/u+(R(6*m,u) if r == 2 else R(6*w,Dr))),
        "all": R(colors*Dr-6*max(Dr,w)-global_loss,S)}
    pref = colors-1-int(r == 2)
    if pref > 0:
        margins["first"] = R(pref*(Dr-6*w)-global_loss,S)
    method = max(margins,key=margins.get)
    best = margins[method]
    return [n,q,s,colors,Dr,w,m,str(global_loss/S),str(side_loss/u),
            method if best > 0 else "local",str(best)]


def make_tables():
    tables = {"tail":[],"middle":[],"small":[]}
    for n in range(3,40):
        k = {3:9,4:8,5:5,6:5}.get(n,4)
        x = majorants(n,k)
        assert x > R(86,1000)
        tables["tail"].append([n,k,str(x)])
        for r,f,q in qset(k):
            for s in [1,-1]:
                if n == 3 and q == 2 and s == -1:
                    continue
                if n < 17:
                    tables["small"].append(estimate(n,q,s,r,f))
                else:
                    v = large_codes(n,q,s,r,f)
                    assert v > R(84,100)
                    tables["middle"].append([n,q,s,str(v)])
    return tables


def compare(actual,expected):
    assert set(actual) == set(expected)
    for name,rows in expected.items():
        assert len(actual[name]) == len(rows)
        for x,y in zip(actual[name],rows):
            assert x == y, (name,x,y)
    exc = sorted((z[0]*z[2],z[1]) for z in actual["small"] if z[-2] == "local")
    assert exc == [(-6,2),(-5,2),(-4,2),(-4,3),(-3,3),(-3,8),(3,2),(3,3),(3,4),(4,2),(4,3)]



def read_gap():
    text = Path("audit_typea.log").read_text(encoding="utf-8").splitlines()
    inv = [json.loads(s[len("Flag inventory "):]) for s in text if s.startswith("Flag inventory ")]
    assert len(inv)==2
    for a,m,b,c in zip(inv,[46,8],[4608,8000],[3456,6000]):
        assert sum(w for _,w in a)==m
        assert sum(w for (i,j,k),w in a if i>=b and j>=c)>=3
    text = [s for s in text if not s.startswith("Flag inventory ")]
    names = ["One side"]*3+["Unitary five","Unitary frames"]+["Flags"]*4
    assert text[-1] == "typea checks passed" and len(text)==len(names)+1
    rows = []
    for label,s in zip(names,text):
        assert s.startswith(label+" [") and s.endswith("]")
        rows.append(json.loads(s[len(label):]))
    return rows


def local_checks(obj,rows,old):
    assert set(obj)=={"L33","L34","L43","U33","U42","U43","U52","U62"}
    for i,(key,want,q,loss,cap) in enumerate([
            ("U33",[6048,6048,32,27,3],7,1,7),
            ("U42",[25920,25920,64,81,5],5,4,5),
            ("L34",[20160,60480,64,27,31],35,3,7)]):
        row = rows[i]
        assert row[:5]==want and len(row)==9
        assert obj[key]==dict(orbit_pairs=q*q,counts=row[5:])
        assert row[5]-loss>cap and row[6]>loss and row[7]>=2
    assert obj["U52"]=={"double":rows[3]}
    assert sum(a*b for a,b in rows[3])==13685760 and rows[3][-1]==[243**2,192]
    assert obj["U62"]=={"frames":rows[4]}
    frames = rows[4]
    assert sum(frames[0])==sum(a*b for a,b in frames[1])==157696
    assert sum(k for k in frames[0] if k%2187==0)==65610
    assert sum(b for a,b in frames[1])==46
    assert frames[2:]==[8064,15168,28627776,389590584192]
    assert frames[2]-11>2187
    for i,(key,want,limits) in enumerate([
        ("L33",[5616,3,4,13,7,7],[3,0,0]),
        ("L33",[5616,13,33,27,9,7],[7,250,233]),
        ("L43",[6065280,3,4,65,29,3],[3,4608,3456]),
        ("U43",[3265920,3,4,35,21,3],[3,8000,6000])]):
        row = rows[5+i]
        assert len(row)==10 and row[:6]==want
        cells = obj[key]["cells"]
        assert len(cells)==len(set(map(tuple,cells)))==want[5]
        assert all(len(v)==(9 if i<2 else 16) and all(type(x) is int and
                   0<=x<(9 if i==3 else 3) for x in v) for v in cells)
        if i==1:
            v = obj[key]["thirteen"]
            assert v==row[4:6]+row[7:] and row[9]<=21 and row[7]>=250
        else:
            v = obj[key]["three"]
            assert len(v)==6 and v[:2]==row[4:6]
            assert all(x>=z for x,z in zip(v[2:5],limits))
        assert all(x>=z for x,z in zip(row[6:9],limits))
    # Old group data enter only through certified losses.
    def first(S,primes,loss):
        Q = [r for r in old if r[0]==S]
        assert [int(r[3]) for r in Q]==primes and all(int(r[9])==1 for r in Q)
        n = int(Q[0][1])
        assert all(int(r[5])==n*int(r[4]) for r in Q)
        D,W,*_ = [int(r[6])**2//int(r[4]) for r in Q]
        assert W==max(int(r[6])**2//int(r[4]) for r in Q[1:])
        assert loss==sum(R(int(r[8]),int(r[4])) for r in Q[2:])
        firstbad = R(int(Q[0][8]),int(Q[0][4]))
        other = R(int(Q[1][8]),int(Q[1][4])) if S=="PSU(3,8)" else n-rows[3][-1][1]*W
        value = (n-firstbad-2*D)*(1-R(4*W,D))-other-loss
        assert D>4*W and value>0
        return str(value)
    return [first("PSU(3,8)",[2,3,7,19],99),first("PSU(5,2)",[2,3,5,11],115)]


def exceptions():
    obj = json.loads(Path("type_a_local.json").read_text(encoding="utf-8"))
    rows = read_gap()
    old = [s.split("\t") for s in Path("simple_cases.tsv").read_text().splitlines()[1:]]
    print("Small-case deletion margins",local_checks(obj,rows,old))
    count = 0
    for k in sorted(obj):
        bad = deepcopy(obj)
        if "counts" in bad[k]:
            bad[k]["counts"][0] -= 1
        elif "three" in bad[k]:
            bad[k]["cells"].pop()
        else:
            bad[k] = {}
        try:
            local_checks(bad,rows,old)
        except AssertionError:
            count += 1
        else:
            raise AssertionError("corrupt local case accepted")
    for j in [5,6,7,8]:
        bad = deepcopy(rows)
        bad[j][6] = 0
        try:
            local_checks(obj,bad,old)
        except AssertionError:
            count += 1
        else:
            raise AssertionError("corrupt flags row accepted")
    assert count==12
    print("Independent geometric and GAP checks agree on the required bounds.",
          "Rejected",count,"local mutations.")

def main():
    data = json.loads(Path("type_a.json").read_text(encoding="utf-8"))
    expected = make_tables()
    compare(data,expected)
    tests = []
    for name in ["tail","middle","small"]:
        test = deepcopy(data)
        test[name].pop(0)
        tests.append(test)
    for i in [3,4,5,6,7,8,-2,-1]:
        test = deepcopy(data)
        test["small"][0][i] = "corrupted"
        tests.append(test)
    for test in tests:
        try:
            compare(test,expected)
        except AssertionError:
            pass
        else:
            raise AssertionError("corrupt type A row accepted")
    print("Independent type A check",[(k,len(v)) for k,v in expected.items()])
    print("Rejected",len(tests),"mutations. All arithmetic rows agree.")


if __name__ == "__main__":
    main()
    exceptions()
