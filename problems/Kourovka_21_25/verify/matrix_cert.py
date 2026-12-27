"""Order-eight field degree tests for the exceptions in coverage.json.

Usage: python -B matrix_cert.py search (then verify). Matrix entries are base-p
digits in the field representation in models.py. Vectors are columns.
"""
from pathlib import Path
from random import Random
from itertools import groupby
from math import lcm
import json, sys
import numpy as np
from models import Field, field_size
from small_profiles import factor, part

def checkprime(p):
    assert p>2 and factor(p)=={p:1}

def rank(F,X):
    u=X.copy()
    t=0
    for i in range(u.shape[1]):
        nz=np.flatnonzero(u[t:,i])
        if not nz.size:continue
        j=t+nz[0]
        if j!=t:u[[t,j]]=u[[j,t]]
        rows=t+1+np.flatnonzero(u[t+1:,i])
        if rows.size:
            a=F.M[F.neg[u[rows,i]],F.inv[u[t,i]]]
            u[rows,i:]=F.A[u[rows,i:],F.M[a[:,None],u[t,i:]]]
        t+=1
        if t==u.shape[0]:break
    return t

class Test:
    def __init__(self,n,h,q):
        self.n=n
        self.h=h
        self.q=q
        p,f=field_size(q)
        self.p=p
        self.f=f
        F=self.F=Field(q)
        self.id=np.eye(n,dtype=np.int64)
        # Q(x)=x^t D x. For a symplectic group D gives a reference refinement
        # in characteristic two. J is always the polar or alternating matrix.
        D=np.zeros((n,n),dtype=np.int64)
        for i in range(0,n-1,2):D[i,i+1]=1
        if h=='-':
            D[-2,-2]=1
            D[-1,-1]=next(d for d in range(1,q)
                    if all(F.A[F.A[F.M[u,u],u],d]!=0 for u in range(q)))
        if h=='B':
            assert q%2 and n%2
            D[-1,-1]=1
        self.D=D
        self.J=F.A[D,F.neg[D.T] if h=='S' else D.T]
        assert rank(F,self.J)==n
        self.ell=max(r for r in factor(q**4+1)
                     if r>17 and all(pow(p,j,r)!=1 for j in range(1,8*f)))
        checkprime(self.ell)
        assert pow(p,8*f,self.ell)==1 and pow(q,4,self.ell)==self.ell-1
        a=p
        while a<n:a*=p
        self.T=a*lcm(*(q**(2*i)-1 for i in range(1,n//2+1)))
        if q!=p:
            # shape (m,k) times (k,n)
            self.acc=lambda Z: np.bitwise_xor.reduce(Z,axis=1) if p==2 else F.total(Z[:,i,:] for i in range(Z.shape[1]))

    def mm(self,A,B):
        if self.p==self.q:return (A@B)%self.q
        return self.acc(self.F.M[A[:,:,None],B[None,:,:]])

    def power(self,A,e):
        R=self.id
        while e:
            if e&1:R=self.mm(R,A)
            e//=2
            if e:A=self.mm(A,A)
        return R

    def draw(self,rng):
        F=self.F
        out=self.id
        for _ in range(2*self.n):
            while True:
                v=np.array([[rng.randrange(self.q)] for _ in range(self.n)],dtype=np.int64)
                z=self.mm(v.T,self.mm(self.D,v))[0,0]
                if (z or self.h=='S') and v.any():break
            c=rng.randrange(1,self.q) if self.h=='S' else F.neg[F.inv[z]]
            B=self.mm(self.J,v)
            edge=F.M[F.M[c,v],B.T]
            out=self.mm(F.A[self.id,edge],out)
        return out

    def check_side(self,A,r):
        n=self.n
        F=self.F
        checkprime(r)
        assert r!=self.p and A.shape==(n,n) and (A>=0).all() and (A<self.q).all()
        assert not np.array_equal(A,self.id) and np.array_equal(self.power(A,r),self.id)
        assert np.array_equal(self.mm(A.T,self.mm(self.J,A)),self.J)
        if self.h!='S':
            X=self.mm(A.T,self.mm(self.D,A))
            assert np.array_equal(X.diagonal(),self.D.diagonal())

    def common(self,A,B):
        F=self.F
        # vec(U X - X U) in row-major coordinates.
        def eq(U):
            return F.A[np.kron(U,self.id),F.neg[np.kron(self.id,U.T)]]
        return rank(F,np.vstack([eq(A),eq(B)]))!=self.n**2-1

    def quad_shared(self,A,B):
        if self.h!='S' or self.p!=2:return False
        F=self.F
        def eq(U):
            z=self.mm(U.T,self.mm(self.D,U)).diagonal()
            return np.column_stack((F.A[F.M[U.T,U.T],self.id],z))
        C=np.vstack([eq(A),eq(B)])
        return rank(F,C)==rank(F,C[:,:-1])

    def spans(self,A,B,Y):
        Z=self.F.A[Y,self.F.neg[self.id]]
        if rank(self.F,Z)!=8:return False
        j=np.flatnonzero(Z.any(axis=0))[0]
        U=Z[:,j:j+1]
        i=0
        while i<U.shape[1]:
            v=U[:,i:i+1]
            for C in (A,B):
                T=np.hstack([U,self.mm(C,v)])
                if rank(self.F,T)==T.shape[1]:
                    U=T
                    if U.shape[1]==self.n:return True
            i+=1
        return False

    def project(self,A,r):
        # Produce a matrix of order r by taking powers. Return None on failure.
        d=self.T//part(self.T,r)
        V=self.power(A,d)
        while d<self.T and not np.array_equal(V,self.id):
            W=self.power(V,r)
            if np.array_equal(W,self.id):return V,d
            d*=r
            V=W
        return None

    def search(self,model,targets):
        n,h,q=model
        rng=Random(str(model))
        pool={}
        def get(r):
            if r in pool:return pool[r]
            for _ in range(4000):
                x=self.project(self.draw(rng),r)
                if x is None:continue
                U=x[0]
                if 2*rank(self.F,self.F.A[U,self.F.neg[self.id]])<n:continue
                self.check_side(U,r)
                pool[r]=U
                return U
            raise ValueError(('no side',model,r))
        for item in targets:
            r,s=item[3:]
            for attempt in range(1,201):
                if attempt%12==0:
                    pool.pop(r,None)
                    pool.pop(s,None)
                A=get(r)
                D=get(s)
                P=self.draw(rng)
                # Inverse via the form. Compute J^-1 once by field elimination.
                if not hasattr(self,'Ji'):
                    T=np.hstack((self.J,self.id))
                    F=self.F
                    for i in range(n):
                        j=i+np.flatnonzero(T[i:,i])[0]
                        T[[i,j]]=T[[j,i]]
                        T[i]=F.M[F.inv[T[i,i]],T[i]]
                        a=F.neg[T[:,i]]
                        a[i]=0
                        T=F.A[T,F.M[a[:,None],T[i]]]
                    assert np.array_equal(T[:,:n],self.id)
                    self.Ji=T[:,n:]
                inv=self.mm(self.Ji,self.mm(P.T,self.J))
                assert np.array_equal(self.mm(P,inv),self.id)
                B=self.mm(self.mm(P,D),inv)
                if self.quad_shared(A,B):continue
                W=self.id
                word=''
                for i in range(22):
                    if i==0:
                        W=self.mm(A,B)
                        word='AB'
                    else:
                        for _ in range(1+rng.randrange(4)):
                            j=rng.randrange(2)
                            W=self.mm(W,(A,B)[j])
                            word+='AB'[j]
                    got=self.project(W,self.ell)
                    if got is None:continue
                    Y,d=got
                    if not self.spans(A,B,Y) or self.common(A,B):break
                    row=[*item,A.tolist(),B.tolist(),word,self.ell,d,attempt]
                    self.verify(item,row)
                    yield row
                    break
                else:
                    continue
                if got is not None and self.spans(A,B,Y) and not self.common(A,B):break
            else:raise ValueError(('no witness',item))

    def verify(self,item,row):
        assert row[:5]==item and tuple(item[:3])==(self.n,self.h,self.q)
        n,h,q,r,s,M,N,word,ell,d,attempt=row
        assert all(type(i)==int and 0<=i<q for T in (M,N) for v in T for i in v)
        A,B=(np.array(T,dtype=np.int64) for T in (M,N))
        self.check_side(A,r)
        self.check_side(B,s)
        assert type(d)==int and d>0 and word and set(word)<={'A','B'}
        W=self.id
        for i in word:W=self.mm(W,A if i=='A' else B)
        Y=self.power(W,d)
        assert ell==self.ell and not np.array_equal(Y,self.id)
        assert np.array_equal(self.power(Y,ell),self.id)
        assert self.spans(A,B,Y)
        assert not self.common(A,B)
        assert not self.quad_shared(A,B)

def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    key=lambda c:tuple(c[:3])
    items=json.loads(Path('coverage.json').read_text())['targets']
    out=Path('matrix_cert.jsonl')
    assert sys.argv[1:] in (['search'],['verify'])
    if sys.argv[1]=='search':
        rows=[]
        with out.open('w') as dst:
            for model,group in groupby(items,key):
                print(model,'completed',len(rows),flush=True)
                for row in Test(*model).search(model,group):
                    print(json.dumps(row,separators=(',',':')),file=dst,flush=True)
                    rows.append(row)
    else:
        rows=[json.loads(line) for line in out.read_text().splitlines()]
        assert len(items)==len(rows)
        prev=None
        for item,row in zip(items,rows):
            if key(item)!=prev:
                prev=key(item)
                test=Test(*prev)
            test.verify(item,row)
    print('New matrix certificates:',len(rows),'models:',len(set(map(key,items))),
          'diagonal:',sum(t[3]==t[4] for t in items),'maximum trials:',max(t[-1] for t in rows))
if __name__=='__main__':
    main()
