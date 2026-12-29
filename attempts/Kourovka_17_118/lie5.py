"""Independent upper-bound calculation for 17.118 at p=5.

All spanning rules are consequences of universal Lie identities. This program
does not require dimensions, group data, or a presentation of R(4,5) as input.
Use Python 3 with NumPy and the small f5rows library in this directory.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
import sys, json, gzip
from pathlib import Path
from itertools import combinations
import ctypes as ct
import time
import numpy as np

P=5
N=4
indices=range(N)
dt=np.uint8
lib=ct.CDLL(str(Path(__file__).resolve().with_name('f5rows.dll' if os.name=='nt' else 'f5rows.so')))
mat=np.ctypeslib.ndpointer(dtype=dt,ndim=2,flags=('C_CONTIGUOUS','ALIGNED'))
lib.product5.argtypes=[ct.c_int]*3+[mat]*3
lib.product5.restype=None
lib.rules5.argtypes=[ct.c_int]*2+[mat]*2
lib.insert5.argtypes=[ct.c_int]*2+[mat]*2+[np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags='C_CONTIGUOUS')]
lib.insert5.restype=lib.rules5.restype=ct.c_int

def mul(a,b):
    m,k=a.shape
    h,n=b.shape
    assert k==h and max(k,n)<=4095 and m<=4095
    c=np.zeros((m,n),dtype=dt)
    if min(m,n,k):
        lib.product5(m,k,n,np.ascontiguousarray(a),np.ascontiguousarray(b),c)
    return c

def add(w,i,t=1):
    return w[:i]+(w[i]+t,)+w[i+1:]

def weights(n,k=N):
    if k==1:
        yield (n,)
    else:
        for j in range(n+1):
            for w in weights(n-j,k-1):
                yield (j,)+w

unit=[add((0,)*N,i) for i in indices]
derivs=[(i,y,z) for i in indices for y,z in combinations(indices,2)]
def shift(w,d,t=1):
    i,y,z=d
    return add(add(add(w,i,-t),y,t),z,t)

class Space:
    def __init__(self,w):
        self.w=w
        self.starts=[]
        self.m=0
        if sum(w)==1:
            self.m=self.d=1
            self.keep=np.array([0],dtype=int)
            self.R=np.ones((1,1),dtype=dt)
            return
        for j in indices:
            self.starts.append(self.m)
            if w[j]:
                self.m+=spaces[add(w,j,-1)].d
        self.starts.append(self.m)
        assert self.m<=4095, (w,self.m)
        self.ech=np.zeros((self.m,self.m),dtype=dt)
        self.rank=0
        self.sources=[]

    def block(self,j):
        return slice(self.starts[j],self.starts[j+1])

    def insert(self,rows,op,source=None):
        m,n=rows.shape
        assert n==self.m and m<=4095
        if m and n:
            pivots=np.full(m,-1,dtype=np.int32)
            self.rank+=lib.insert5(m,n,np.ascontiguousarray(rows),self.ech,pivots)
            for t in np.flatnonzero(pivots>=0):
                self.sources.append([int(pivots[t]),op,0 if source is None else int(source[t])])

    def finish(self):
        self.keep=np.flatnonzero(self.ech.diagonal()==0)
        self.piv=np.flatnonzero(self.ech.diagonal()!=0)
        self.d=len(self.keep)
        assert self.rank+self.d==self.m and len(self.sources)==self.rank
        self.R=np.zeros((self.m,self.d),dtype=dt)
        assert lib.rules5(self.m,self.d,self.ech,self.R)==0
        assert np.array_equal(self.R[self.keep],np.eye(self.d,dtype=dt))
        # Check every echelon relation after back substitution.
        assert not mul(self.ech[self.piv],self.R).any()
        del self.ech

spaces={u:Space(u) for u in unit}

def derivative_raw(s,a,d,old):
    """Rows D[col] before reduction in target a. D maps x_i to [x_y,x_z]."""
    i,y,z=d
    assert shift(s.w,d)==a.w and s.w[i]>0
    arr=np.zeros((s.m,a.m),dtype=dt)
    for x in indices:
        if not s.w[x]: continue
        b=add(s.w,x,-1)
        row=s.block(x)
        # [D(basis), x]
        if b[i]:
            arr[row,a.block(x)]=old[b,d]
        if x==i:
            # [basis,[y,z]] = [[basis,y],z] - [[basis,z],y].
            u=spaces[add(b,y)]
            v=spaces[add(b,z)]
            arr[row,a.block(z)]=(arr[row,a.block(z)]+u.R[u.block(y)])%5
            arr[row,a.block(y)]=(arr[row,a.block(y)]+5-v.R[v.block(z)])%5
    return arr

def reduce_derivatives(a,old):
    future=[]
    for d in derivs:
        b=shift(a.w,d,-1)
        if min(b)<0 or not b[d[0]]: continue
        s=spaces[b]
        if sum(b)==1:
            i,y,z=d
            r=np.zeros((1,a.m),dtype=dt)
            r[:,a.block(z)]=1
            future.append(((b,d),r))
        else:
            raw=derivative_raw(s,a,d,old)
            keep=raw[s.keep]
            if len(s.piv):
                # Differentiate the known relation for each non-retained column.
                a.insert((raw[s.piv]+5-mul(s.R[s.piv],keep))%5,5+derivs.index(d),s.piv)
            future.append(((b,d),keep))
    return future

def K(a,u):
    """K_n on initial u and the remaining letters in increasing order.
    Sum the bracket actions of four copies of prod exp(t_i X_i) - 1.
    The target is left in raw columns, all shorter brackets use proven rules.
    """
    w=a.w
    beta=add(w,u,-1)
    assert 0<=min(beta) and max(beta)<=4
    fact=[1,1,2,1,4]
    invfact=[1,1,3,1,4]
    rows={unit[u]:np.ones((1,1),dtype=dt)}
    for step in range(4):
        old=rows
        for j in indices:
            nxt=dict(rows)
            for v,data in rows.items():
                for r in range(1,w[j]-v[j]+1):
                    v=add(v,j)
                    if v==w:
                        tmp=np.zeros((1,a.m),dtype=dt)
                        tmp[:,a.block(j)]=data
                        data=tmp
                    else:
                        c=spaces[v]
                        data=mul(data,c.R[c.block(j)])
                    nxt[v]=(nxt.get(v,0)+invfact[r]*data)%5
            rows=nxt
        for v,data in old.items():
            rows[v]=(rows[v]+5-data)%5
    out=rows[w]
    for t in beta:
        out=(out*fact[t])%5
    return out

def add_relations(a):
    w=a.w
    n=sum(w)
    if n==2:
        # [x,x] = 0, [x,y] + [y,x] = 0.
        a.insert(np.ones((1,a.m),dtype=dt),0)
    if n in (5,9):
        for u in indices:
            if w[u] and max(add(w,u,-1))<=4:
                a.insert(K(a,u),1+u)

def main(limit):
    start=time.perf_counter()
    old={}
    print('n    raw   eliminated   retained  max_width  max_letter  seconds',flush=True)
    checked=False
    for n in range(2,limit+1):
        new={}
        raw=dim=maxwidth=maxletter=0
        for w in weights(n):
            a=Space(w)
            add_relations(a)
            future=reduce_derivatives(a,old)
            a.finish()
            spaces[w]=a
            for key,arr in future:
                new[key]=mul(arr,a.R)
            raw+=a.m
            dim+=a.d
            maxwidth=max(maxwidth,a.m)
            if a.d:
                maxletter=max(maxletter,max(w))
            if w==(4,3,3,3):
                r=K(a,0)
                result=mul(r,a.R)
                print('K13 at (4,3,3,3): raw nonzeros',np.count_nonzero(r),
                      'of',a.m,'reduced nonzeros',np.count_nonzero(result),'of',a.d,flush=True)
                checked=not result.any()
        old=new
        print(f'{n:2} {raw:7} {raw-dim:9} {dim:10} {maxwidth:9} {maxletter:9} {time.perf_counter()-start:9.2f}',flush=True)
        if dim==0: break
    if dim==0 and checked:
        assert not any(s.d and max(w)>=7 for w,s in spaces.items())
        hints=[[w,sorted(s.sources)] for w,s in spaces.items() if sum(w)>1 and s.sources]
        data=json.dumps(hints,separators=(',',':')).encode('ascii')
        Path(__file__).with_name('lie5_hints.json.gz').write_bytes(gzip.compress(data,mtime=0))
        print('Wrote',sum(len(x) for w,x in hints),'pivot sources.')
        print('PASS: K13 vanishes and every surviving word uses each letter at most six times.')
    else:
        print('INCOMPLETE: zero terminal weight and K13 check both required.')
        return 1
    return 0

if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required.')
    raise SystemExit(main(int(sys.argv[1]) if len(sys.argv)>1 else 21))
