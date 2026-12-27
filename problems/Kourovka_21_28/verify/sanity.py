"""Round 3. Python standard library only. Run next to patched/ with python -B sanity.py."""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from math import gcd, lcm, prod, isqrt
from collections import Counter
import tarfile
if not __debug__:
    raise RuntimeError("Enable assertions")
goal = Q(89,325)
def check(label, x, y):
    assert x == y and x >= goal, (label, x, y)
    print(label, x, "margin", x-goal)

# Read only four named ordinary-table files. Split at literal record markers.
with tarfile.open(Path(__file__).parent/'patched/ctbllib-1.3.11.tar.gz') as lib:
    def raw(stem):
        data = lib.extractfile('ctbllib-1.3.11/data/cto'+stem+'.tbl').read()
        return data.decode('latin1').replace('\\\n','')
    def numbers(s):
        return [int(t) for t in s.split(']')[0].split(',')]
    def fusion(g,h,cfile,ffile):
        _, tail = raw(cfile).split('MOT("'+g+'",')
        c = numbers(tail.split('[',2)[2])
        _, tail = raw(ffile).split(f'ALF("{h}","{g}",')
        f = numbers(tail.split('[',1)[1])
        assert sum(Q(1,v) for v in c)==1 and f.count(1)==1 and min(f)==1 and max(f)<=len(c)
        omitted=[i for i in range(1,len(c)+1) if i not in f]
        return f,[c[i-1] for i in omitted],omitted,c[0]
    f,c,ix,size = fusion("2F4(2)'","2^2.2^8:s3","twis1","misc1")
    assert ix==[8,14,17,18] and c==[50,10,13,13] and len(f)==27
    assert size==17971200 and sum(size//z for z in c)==4921344
    check("Tits",sum(Q(1,z) for z in c),goal)
    f,c,ix,size = fusion("O7(3)","O7(3)M11","orth1","max21")
    assert len(set(f))==28 and size==362880*12636
    assert f==[1,3,4,6,9,10,15,14,16,24,30,33,39,40,49,53,2,4,12,15,18,25,27,31,29,35,41,45,52,58]
    check("O7(3)M11",sum(Q(1,z) for z in c),Q(15141031,32752512))

# F4 in Euclidean coordinates. Generate all elements from swaps, sign, half-root.
# Store twice each matrix. Phi4 and Phi8 occur iff A^2+I or A^4+I is singular.
I = tuple(2*int(i==j) for i in range(4) for j in range(4))
def reflect(a):
    r = [a[i:i+4] for i in range(0,16,4)]
    yield r[0]+r[2]+r[1]+r[3]
    yield r[0]+r[1]+r[3]+r[2]
    yield a[:12]+tuple(-v for v in a[12:])
    s = (1,-1,-1,-1)
    t = [sum(s[i]*r[i][j] for i in range(4)) for j in range(4)]
    assert all(v%2==0 for v in t)
    yield tuple(v-s[i//4]*t[i%4]//2 for i,v in enumerate(a))
def square(a):
    return tuple(sum(a[4*i+k]*a[4*k+j] for k in range(4))//2 for i in range(4) for j in range(4))
def has(a):
    b = [x+y for x,y in zip(a,I)]
    return sum((-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])*
               prod(b[4*i+j] for i,j in enumerate(p)) for p in permutations(range(4)))==0
W={I}; stack=[I]
while stack:
    for a in reflect(stack.pop()):
        if a not in W: W.add(a); stack.append(a)
assert len(W)==1152
m=Counter((has(a),has(square(a))) for a in map(square,W))
print("F4 (Phi4,Phi8) histogram",dict(m))
check("F4 triality",sum(n*(1-Q(1,5**a*17**b)) for (a,b),n in m.items())/len(W),Q(563,2040))

# Long signed cycles are disjoint here. Degree j for positive odd, 2j for negative.
def long(n):
    v=Q(0)
    for j in range(n//2+1,n+1):
        if (n==16 and j%3==0) or (n==18 and j==18): continue
        for d in ([j,2*j] if j%2 else [2*j]):
            p=d+1
            while any(p%k==0 for k in range(2,isqrt(p)+1)): p+=d
            v+=Q(p-1,2*j*p)
    return v
check("B16 / cubic",long(16),Q(38890164,140590927))
assert [(m,k) for m in range(2,40) for k in range(2,6) if m**k<=39 and
        sum(m%p==0 for p in (2,3,5))>=2]==[(6,2)]
check("D18+ / 6 tensor 6",long(18),Q(14434739893361,32770198583503))

# B4(3). Enumerate W(B4) literally, then all torus exponents of even total parity.
fail=Q(0)
for w in permutations(range(4)):
    for signs in product((-1,1),repeat=4):
        left=set(range(4)); lengths=[]
        while left:
            i=min(left); j=0; s=1
            while i in left:
                left.remove(i); j+=1; s*=signs[i]; i=w[i]
            lengths.append(3**j-s)
        killed=2*lcm(*range(1,12))
        count=sum(any(t*killed%v for t,v in zip(a,lengths)) for a in product(*map(range,lengths)) if sum(a)%2==0)
        fail+=Q(count,prod(lengths)//2)
check("B4(3) / signed permutation multiple",fail/384,Q(147,533))

# A closer internal threshold in §19.2. Sum directly over two ordinary
# partitions (positive and negative lengths), keeping an even number of minuses.
from math import factorial
def parts(n,lo=1):
    if not n: yield ()
    for i in range(lo,n+1):
        for t in parts(n-i,i): yield (i,)+t
def denominator(t):
    return prod((2*i)**a*factorial(a) for i,a in Counter(t).items())
mass=lost=0
for k in range(13):
    for pos,neg in product(parts(k),parts(12-k)):
        if len(neg)%2: continue
        w=Q(2,denominator(pos)*denominator(neg))
        mass+=w
        # Positive 7 or 11. Degree 8 on positive 8 or negative 4,12.
        lost+=w/(29**pos.count(7)*23**pos.count(11)*17**(pos.count(8)+neg.count(4)+neg.count(12)))
assert mass==1
check("D12+ / binary leaf 7,8,11",1-lost,Q(52794,192763))
