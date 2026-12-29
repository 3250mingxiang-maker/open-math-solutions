"""Build exact matrices in batches. See split_matrix.py for the independent DP."""
from split_matrix import patterns, determinant, strip
from math import gcd
from pathlib import Path
from random import Random
from time import perf_counter
import os, sys, json, ctypes as ct

root = Path(__file__).resolve().parent
dirhandle = os.add_dll_directory(str(root/'localmath'/'gmpy2.libs'))
batch = ct.CDLL(str(root/'split_gmp.dll')).batch
iptr = ct.POINTER(ct.c_int)
batch.argtypes = [ct.c_int,ct.c_int,iptr,ct.c_int,ct.c_int,iptr,ct.c_int,iptr,ct.c_int,ct.c_char_p]
batch.restype = ct.c_int


def array(v):
    return (ct.c_int*len(v))(*v)


def many(n, X, targets, omit=False):
    d = len(X)
    assert all(len(J)==d-int(omit) and len(set(J))==len(J) and
               all(0<=j<n for j in J) for J in targets)
    assert d-int(omit)>=1
    ops = []
    ids = {(j,):j for j in range(n)}
    def build(J):
        if J not in ids:
            split = len(J)//2
            l = build(J[:split])
            r = build(J[split:])
            ids[J] = n + len(ops)//2
            ops.extend((l,r))
        return ids[J]
    end = [build(J) for J in targets]
    width = d if omit else 1
    stride = 2048
    data = ct.create_string_buffer(width*stride*len(targets))
    status = batch(d,n,array(X),int(omit),len(ops)//2,array(ops),len(end),array(end),stride,data)
    if status: raise ArithmeticError(('batch failed', status))
    def get(i):
        s = data[i*stride:(i+1)*stride].split(b'\0',1)[0]
        return int(s,16)
    return [{J:get(i*len(targets)+j) for j,J in enumerate(targets)}
            for i in range(width)]


def gen_rows(B):
    """T has m+1 points. Omit one x for the negative group.
    If n is odd x is neutral, else x joins the positive group."""
    n=len(B)
    m=n//2
    pats = patterns(n)
    R, T = B[:n-m-1], B[n-m-1:]
    plus = sorted({P for a,P,N,z in pats})
    minus = sorted({N for a,P,N,z in pats})
    if n%2:
        AP = many(n,R,plus)[0]
    else:
        U = sorted({P[:j]+P[j+1:] for P in plus for j in range(m)})
        A0 = many(n,R,U)[0]
    AN = many(n,T,minus,True)
    rows = []
    for i,x in enumerate(T):
        if n%2:
            order = tuple(R)+tuple(T[:i]+T[i+1:])+(x,)
        else:
            AP = {P:sum(x**y*A0[P[:j]+P[j+1:]] for j,y in enumerate(P)) for P in plus}
            order = tuple(R)+(x,)+tuple(T[:i]+T[i+1:])
        values=[0]*(m+1)
        for a,P,N,z in pats:
            values[a] += AP[P]*AN[i][N]*(1 if z is None else x**z)
        rows.append((order,values))
    return rows


def certify(n,seed=20100,verbose=True):
    t0 = perf_counter()
    m = n//2
    rng=Random(seed+n)
    rows=[]
    tests=[]
    D=0
    for i in range(6):
        B=rng.sample(range(1,n+1),n)
        rows.extend(gen_rows(B))
        assert len(rows)==(i+1)*(m+1)
        indices=list(range(i*(m+1),(i+1)*(m+1)))
        for j in range(1 if i==0 else 4):
            if j:
                indices=rng.sample(range(len(rows)),m+1)
            det=determinant([rows[k][1] for k in indices])
            tests.append(indices)
            if det:
                D=gcd(D,strip(det,n+1))
            if verbose:
                print(n,'batch',i+1,'trial',j+1,'det_bits',abs(det).bit_length(),
                      'gcd',D if D.bit_length()<90 else str(D.bit_length())+' bits',
                      'seconds',round(perf_counter()-t0,2),flush=True)
            if D==1:
                return dict(n=n,orders=[r[0] for r in rows],tests=tests)
    raise ValueError(('rank not established',n,D.bit_length(),D if D.bit_length()<100 else None))


def run(lo,hi):
    dest=root/'split_certificates'
    dest.mkdir(exist_ok=True)
    for n in range(lo,hi+1):
        data=certify(n)
        (dest/f'{n}.json').write_text(json.dumps(data,indent=None),encoding='utf8')
        print('PASS',n,'all p >',n+1,flush=True)


if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    run(int(sys.argv[1]),int(sys.argv[-1]))
