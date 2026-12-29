"""Projected right-ideal calculation in the class-19 norm test over F_7.
Words use x,y,z. Force a block of letters after a specified number of positions.
Only consequences of the six-factor symmetrizer are used. Surviving dimensions
are upper bounds. Run with no arguments for the terminal checks in solution.md.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
from itertools import product
from functools import cache
from collections import defaultdict
from time import perf_counter
import sys
import numpy as np

def zeros(m,n):
    return np.zeros((m,n),dtype=np.uint8)

def mm(a,b):
    assert a.shape[1]==b.shape[0] and a.shape[1]<=16000
    if not a.size or not b.size:return zeros(len(a),b.shape[1])
    # 16000 * 6 * 6 < 2^32.
    dtype=np.uint16 if b.shape[0]<=1800 else np.uint32
    a,b=a.astype(dtype),b.astype(dtype)
    return (np.einsum('ij,jk->ik',a,b,dtype=dtype,optimize=False)%7).astype(np.uint8)

def echelon(rows,width):
    if not rows or not width:return np.eye(width,dtype=np.uint8),np.arange(width)
    A=np.ascontiguousarray(np.vstack(rows))
    assert A.shape==(len(rows),width) and width<=16000
    # Each unnormalised coordinate gains at most 36 per pivot.
    U=A.astype(np.uint16 if width<=1800 else np.uint32)
    piv=[]
    for j in range(width):
        t=len(piv)
        hits=np.flatnonzero(U[t:,j]%7)
        if not len(hits):continue
        k=t+hits[0]
        U[[t,k]]=U[[k,t]]
        U[t]=(U[t]%7)*pow(int(U[t,j]),-1,7)%7
        factors=(7-U[t+1:,j:j+1]%7)%7
        U[t+1:,j:]+=factors*U[t,j:]
        piv.append(j)
        if len(piv)==len(A):break
    keep=np.array(sorted(set(range(width)).difference(piv)),dtype=np.int32)
    M=zeros(width,len(keep))
    M[keep]=np.eye(len(keep),dtype=np.uint8)
    for h in range(len(piv)-1,-1,-1):
        j=piv[h]
        assert U[h,j]==1 and not U[h,:j].any()
        M[j]=(7-mm(U[h:h+1,j+1:].astype(np.uint8),M[j+1:]))%7
    assert np.array_equal(M[keep],np.eye(len(keep),dtype=np.uint8))
    assert not mm(A,M).any()
    return M,keep

def plus(v,w):return (v[0]+w[0],v[1]+w[1],v[2]+w[2])
def shift(v,i,r):return v[:i]+(v[i]+r,)+v[i+1:]
abc='xyz'
zero=(0,0,0)
@cache
def wt(t):
    return tuple(t.count(c) for c in abc)
@cache
def is_lyndon(t):
    return all(t<t[i:] for i in range(1,len(t)))
@cache
def blocks(t):
    j=next(i for i in range(1,len(t)) if is_lyndon(t[i:]))
    return t[:j],t[j:]

class Quot:
    def __init__(self,prefix,cap,offset=0):
        self.prefix=prefix
        self.offset=offset
        self.cap=cap
        self.d={zero:1}
        self.R={zero:np.ones((1,1),dtype=np.uint8)}
        self.cols={}
        self.m={}
        self.basis={zero:['']}
        self.letters={i:[] for i in range(1,sum(cap)+1)}

    @cache
    def action(self,b,u,reduce):
        # Right action of a chosen Lie word, stopping before final reduction
        # if we are generating a relation in the current degree.
        w=plus(b,wt(u))
        if not self.d[b] or not self.m[w]:
            return zeros(self.d[b],self.d[w] if reduce else self.m[w])
        if len(u)==1:
            z=self.cols[w,u]
            if reduce:return self.R[w][z]
            out=zeros(self.d[b],self.m[w])
            out[:,z]=np.eye(self.d[b],dtype=np.uint8)
            return out
        x,y=blocks(u)
        def prod(t,s):
            return mm(self.action(b,t,True),self.action(plus(b,wt(t)),s,reduce))
        return (prod(x,y)+7-prod(y,x))%7

    @cache
    def sym(self,S):
        if not S:return self.R[zero]
        w=wt(''.join(S))
        reduce=len(S)<6
        z=zeros(1,self.d[w] if reduce else self.m[w])
        if z.size:
            for i,u in enumerate(S):
                if i and S[i-1]==u:continue
                B=S[:i]+S[i+1:]
                v=self.sym(B)
                if v.any():
                    if not reduce and len(u)==1:
                        z[:,self.cols[w,u]]+=v
                    else:
                        z+=mm(v,self.action(wt(''.join(B)),u,reduce))
            z%=7
        return z

    def bags(self,n,k=6,l=1,start=0,w=zero):
        if k==0:
            if n==0:yield ()
            return
        for j in range(l if k>1 else n,n//k+1):
            for i in range(start if j==l else 0,len(self.letters[j])):
                t=self.letters[j][i]
                b=plus(w,wt(t))
                if any(x>y for x,y in zip(b,self.cap)):continue
                for rest in self.bags(n-j,k-1,j,i,b):yield (t,)+rest

    def run(self,limit):
        assert len(self.prefix)+self.offset<=limit<18 and self.offset>=0
        print('fixed',self.prefix,'after',self.offset,'positions',flush=True)
        start=perf_counter()
        for n in range(1,limit+1):
            W=[w for w in product(*(range(x+1) for x in self.cap)) if sum(w)==n]
            for w in W:
                m=0
                for i,c in enumerate(abc):
                    d=self.d[shift(w,i,-1)] if w[i] else 0
                    self.cols[w,c]=slice(m,m+d)
                    m+=d
                self.m[w]=m
            rows=defaultdict(list)
            if n>=6:
                j=n-5
                self.letters[j]=[s for t in product(abc,repeat=j) if is_lyndon(s:=''.join(t))]
                for bag in self.bags(n):
                    w=wt(''.join(bag))
                    if self.m[w]:
                        r=self.sym(bag)
                        if r.any():rows[w].append(r)
            for w in W:
                pos=n-1-self.offset
                if 0<=pos<len(self.prefix):
                    # Only the block ending in the prescribed letter survives.
                    sl=self.cols[w,self.prefix[pos]]
                    short=[r[:,sl] for r in rows[w]]
                    small,keep=echelon(short,sl.stop-sl.start)
                    keep=keep+sl.start
                    self.R[w]=zeros(self.m[w],len(keep))
                    self.R[w][sl]=small
                else:self.R[w],keep=echelon(rows[w],self.m[w])
                self.d[w]=len(keep)
                B=[s+c for i,c in enumerate(abc) if w[i] for s in self.basis[shift(w,i,-1)]]
                self.basis[w]=[B[j] for j in keep]
            print(n,'raw',sum(self.m[w] for w in W),'max',max(self.m[w] for w in W),
                  'rows',sum(len(rows[w]) for w in W),'kept',sum(self.d[w] for w in W),
                  'largest',max(self.d[w] for w in W),'seconds',round(perf_counter()-start,2),flush=True)
            if not any(self.d[w] for w in W):return n
        return None

def verify():
    # Relabelling x,y,z covers every equality pattern of length 2 or 3.
    triple=('xxx','xxy','xyx','xyy','xyz')
    for offset,patterns,limit in [(0,triple,14),(4,triple,12),(5,('xx','xy'),13)]:
        for word in patterns:
            q=Quot(word,(6,6,6),offset)
            z=q.run(limit)
            assert z is not None,(offset,word)
            print('PASS',word,offset,'zero by length',z,flush=True)
            q.action.cache_clear()
            q.sym.cache_clear()
    print('PASS all projected cases.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    if len(sys.argv)==1:verify()
    else:
        assert sys.argv[1] and set(sys.argv[1])<=set(abc)
        q=Quot(sys.argv[1],(6,6,6),int(sys.argv[3]) if len(sys.argv)>3 else 0)
        if q.run(int(sys.argv[2])) is None:raise SystemExit('Nonzero space remains.')
