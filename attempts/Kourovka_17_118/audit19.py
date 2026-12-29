"""Verify the degree-19 certificate with the standalone audit19.c kernel.
Uses the Python standard library only. 'python -B audit19.py' requires
det19.json.gz and the locally compiled shared library, no solver files.
"""
from ctypes import CDLL, c_ubyte, c_uint32, c_uint64, c_int, POINTER
from itertools import product,permutations
from math import factorial
from pathlib import Path
import gzip, json, hashlib, os, time, sys
import random

here=Path(__file__).resolve().parent
lib=CDLL(str(here/('audit19.dll' if os.name=='nt' else 'audit19.so')))
lib.load19.argtypes=[c_int,POINTER(c_ubyte)]
lib.sample19.argtypes=[c_int,c_uint64]
lib.hist19.argtypes=[c_int,POINTER(c_uint32)]
lib.close19.restype=None
N=factorial(18)//factorial(6)**3
alphabet='0123456789abcdefgh'
def pack(s):
    assert len(s)==18 and sorted(s)==[0]*6+[1]*6+[2]*6
    return sum(a<<(2*i) for i,a in enumerate(s))
def table(data):
    assert isinstance(data,list) and 0<len(data)<50000
    out=bytearray()
    for w,c in data:
        assert type(w) is str and sorted(w)==list(alphabet) and type(c) is int and 0<c<7
        out.extend(alphabet.index(x) for x in w)
        out.append(c)
    return (c_ubyte*len(out)).from_buffer_copy(out)
def reference(data,w):
    # Direct determinant expansion on a single tuple, using the Vandermonde sign.
    z=0
    for s,c in data:
        ix=[alphabet.index(x) for x in s]
        for W in (w,w[::-1]):
            v=c
            for i in range(0,18,3):
                a,b,d=(W[ix[j]] for j in (i,i+1,i+2))
                v*=(b-a)*(d-a)*(d-b)//2
                if not v:break
            z+=v
    return z%7
def literal(h,w,j,F):
    # Enumerate all maps from the labelled prefix onto [0,h) directly.
    z=0
    for f in product(range(h),repeat=j):
        if len(set(f))!=h:continue
        u=tuple(w[b] for b in sorted(range(j),key=f.__getitem__))+w[j:]
        z+=F[u]
    return z%7
def run(data,small=False):
    start=time.perf_counter()
    dt=lambda:round(time.perf_counter()-start,2)
    assert lib.setup19()==N==17153136
    count=lib.load19(len(data),table(data))
    assert 0<count<=N
    print('determinant pairs',len(data),'words',N,'support',count,'seconds',dt(),flush=True)
    rg=random.Random(191187)
    W=[tuple(rg.sample([0,1,2]*6,18)) for _ in range(4)]
    for w in W:
        assert reference(data,w)==lib.sample19(18,pack(w))
    # Directly compare every number of blocks on two small prefixes.
    samples=[]
    for w,j in zip(W,(6,7)):
        F={u+w[j:]:lib.sample19(18,pack(u+w[j:])) for u in set(permutations(w[:j]))}
        assert all(0<=z<=6 for z in F.values())
        samples.append((w,j,F))
    for h in range(1,7):
        if h>1:assert lib.step19(h)==h
        test=[]
        for w,j,F in samples:
            got=lib.sample19(j,pack(w))
            assert got==literal(h,w,j,F)
            test.append(got)
        print('blocks',h,'literal comparisons',test,'seconds',dt(),flush=True)
    total=0
    for j in range(1,19):
        v=(c_uint32*7)()
        assert lib.hist19(j,v)==6
        assert sum(v)==N
        if not small:
            assert v[6 if j==18 else 0]==N,(j,list(v))
        print('prefix',j,'residues 0..6',list(v),flush=True)
        total+=sum(v)
    lib.close19()
    if not small:print('PASS',total,'prefix equations. Q18 = (6!)^3 = 6, shorter prefixes all zero. Seconds',dt())
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    if len(sys.argv)>1:
        assert sys.argv[1:]==['--test']
        # A dense arbitrary input to exercise the recurrence, not a group certificate.
        rg=random.Random(199)
        data=[[''.join(rg.sample(alphabet,18)),rg.randrange(1,7)] for _ in range(900)]
        run(data,True)
    else:
        blob=(here/'det19.json.gz').read_bytes()
        print('certificate sha256',hashlib.sha256(blob).hexdigest(),flush=True)
        run(json.loads(gzip.decompress(blob)))
