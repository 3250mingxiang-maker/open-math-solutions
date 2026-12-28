"""D4(3) triality section. Exact double cosets, Bruhat cells and averaging."""
if not __debug__:
    raise RuntimeError("assertions required")
from itertools import product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import numpy as np

I=np.eye(8,dtype=np.int16)
H=np.kron(np.eye(4,dtype=np.int16),np.array([[1,1],[1,-1]],dtype=np.int16))
J=I[::-1]  # hyperbolic basis

def perm(n):
    if n==1:
        yield (0,)
        return
    for a,b in product(perm(n//2),repeat=2):
        c=tuple(x+n//2 for x in b)
        yield a+c
        yield c+a


def groups():
    per=np.array(list(perm(8)))
    sign=np.array([(1,)+x for x in product([1,2],repeat=7)],dtype=np.int16)
    M=(I[per][None,...]*sign[:,None,:,None]).reshape(-1,8,8)
    P=np.concatenate([M,M@H%3],axis=0)
    assert len(P)==32768
    sq=P@P%3
    W=P[np.all(sq==sq[:,0,0,None,None]*I,axis=(1,2))]
    assert len(W)==1616
    assert np.all(W[0]==I)
    return np.concatenate((M,(-M)%3),axis=0),P,W[1:]


@lru_cache(None)
def allvectors(n):
    return np.asarray(list(product([0,1,2],repeat=n)),dtype=np.int16)


def transverse(F):
    # row representatives for the nonzero singular vectors of W^perp/W
    g=F.copy()
    piv=[]
    for i in range(len(F)):
        r=int(np.flatnonzero(g[i])[0])
        g[i]=g[i]*g[i,r]%3
        for j in range(len(F)):
            if j!=i:
                g[j]=(g[j]-g[i]*g[j,r])%3
        piv.append(r)
    left=sorted(set(range(8))-set(piv))
    vv=allvectors(len(left))[1:]
    cand=vv[(np.sum(vv*vv,axis=1)%3==0) & np.all(vv@g[:,left].T%3==0,axis=1)]
    C=np.zeros((len(cand),8),dtype=np.int16)
    C[:,left]=cand
    return C,g,piv


def frame(F):
    # Solve F R^t = I and subtract the symmetric part.
    M=F.copy()
    U=I[:4,:4].copy()
    piv=[]
    for i in range(4):
        s=np.flatnonzero(M[i])[0]
        piv.append(s)
        scale=M[i,s]
        U[i]=U[i]*scale%3
        M[i]=M[i]*scale%3
        V=M[:,s].copy()
        V[i]=0
        U=(U-V[:,None]*U[i])%3
        M=(M-V[:,None]*M[i])%3
    X=np.zeros((4,8),dtype=np.int16)
    X[:,piv]=U.T
    Y=(X+X@X.T@F)%3
    S=np.vstack([F,Y[::-1]]).T
    assert (S.T@S%3==J).all()
    return S

def cells(W):
    # Unipotent row and column elimination, with the leading projective sign removed.
    Q=W.copy()
    res=np.zeros((len(W),8),dtype=np.int16)
    for j in range(8):
        i=7-np.argmax(Q[:,::-1,j]!=0,axis=1)
        row=Q[np.arange(len(Q)),i,j:].copy()
        a=row[:,0]
        assert np.all(a!=0)
        res[:,j]=2*i+(a==2)
        Q[:,:,j+1:]=(Q[:,:,j+1:]-Q[:,:,j,None]*(row[:,None,1:]*a[:,None,None]))%3
    res=res^(res[:,0:1]%2)
    return [tuple(x) for x in res]


@lru_cache(None)
def fixed(u):
    # On each positive root space an orthogonal monomial induces
    # a signed permutation of the root lines, possibly leaving the positive half.
    m=I[:,np.asarray(u)//2]*(1+np.asarray(u)%2)
    a=int((m.T@J@m%3)[0,7])
    assert np.array_equal(m.T@m%3,I)
    assert np.array_equal(m.T@J@m%3,a*J)
    assert np.array_equal(m@m%3,(m@m%3)[0,0]*I)
    n=0
    b={}
    for j in range(8):
        for i in range(j):
            if i+j<7:
                X=np.zeros((8,8),dtype=np.int16)
                X[i,j]=1
                X[7-j,7-i]=2
                b[tuple(X.flat)]=X
    assert len(b)==12
    while b:
        x=b.popitem()[1]
        y=m@x@m.T%3
        if (x==y).all():
            n+=1
        elif (x==-y%3).all():
            pass
        elif np.tril(y).any():
            continue
        elif tuple(y.flat) in b:
            del b[tuple(y.flat)]
            n+=1
        else:
            del b[tuple((-y%3).flat)]
            n+=1
    return 3**n


tree=[]
def flagenum(M):
    def rec(F,par):
        idx=len(tree)
        layer={}
        tree.append(layer)
        if len(F)==4:
            assert len(par)==1
            k=len(fr)
            tree[idx]=k
            fr.append(frame(F))
            return idx
        C,g,piv=transverse(F)
        tree[idx]=(g,piv,layer)
        assert len(C)==(2240,260,32,4)[len(F)]
        for v in C:
            if v.tobytes() in layer:
                continue
            vs=(v@par)%3
            vs=(vs-vs[:,piv]@g)%3
            mem=np.all(vs==v,axis=1)
            num=rec(np.vstack([F,v]),par[mem])
            for x,z in zip(vs,par):
                layer.setdefault(x.tobytes(),(num,z.T))
        assert len(layer)==len(C)
        return idx
    tree.clear()
    fr=[]
    rec(np.zeros((0,8),dtype=np.int16),M)
    return np.asarray(fr)


def canonical(S):
    # Look up the signed permutation carrying the partial flag to its
    # representative, then carry the unprocessed vectors by that same map.
    F=S[:,:4].T.copy()
    idx=0
    for i in range(4):
        g,piv,layer=tree[idx]
        x=(F[i]-F[i,piv]@g)%3
        idx,m=layer[x.tobytes()]
        F=F@m%3
    return tree[idx]


def transitions(fr):
    t=[]
    gens=[]
    for i,j in ((0,1),(1,2),(2,3),(2,4)):
        p=list(range(8))
        p[i],p[j]=p[j],p[i]
        p[7-i],p[7-j]=p[7-j],p[7-i]
        gens.append(tuple(p))
        N=np.zeros_like(I)
        N[i,j]=1
        N[7-j,7-i]=-1
        sem=[(I+k*N)[:,p]%3 for k in range(3)]
        assert all((m.T@J@m%3==J).all() for m in sem)
        t.append([[canonical(S@m%3) for m in sem] for S in fr])
    return gens,np.asarray(t)


def words(gens):
    levels=[tuple(range(8))]
    w={levels[0]:()}
    for m in levels:
        for i,g in enumerate(gens):
            h=tuple(m[j] for j in g)
            if h not in w:
                w[h]=w[m]+(i,)
                levels.append(h)
    assert len(levels)==192
    return list(w.values())



def main():
    M,P,W=groups()
    assert np.all(P.transpose(0,2,1)@P%3==
                  np.r_[np.ones(len(M)//2,dtype=np.int16),np.full(len(M)//2,2)].astype(np.int16)[:,None,None]*I)
    # Frames give representatives modulo left signed permutations and right U.
    fr=flagenum(M)
    assert len(fr)==2275
    assert all(canonical(x)==i for i,x in enumerate(fr))
    scores=[]
    for S in fr:
        hist=Counter(cells(J@S.T@W@S%3))
        scores.append(sum(k*k*fixed(m) for m,k in hist.items()))
    assert min(scores)==145211 and max(scores)==758623
    assert sum(scores)==403443517
    v=np.array(scores,dtype=np.int64)
    gs,t=transitions(fr)
    assert t.shape==(4,2275,3)
    for m in t:
        assert np.array_equal(np.bincount(m.ravel()),np.full(2275,3))
    # Function application reverses the order of the simple reflections.
    # Store both the maximum and the sum of squares to compare the
    # distributions with the independent computation on 343 flag orbits.
    boxes=[]
    for w in words(gs):
        a=v
        for i in reversed(w):
            a=a[t[i]].sum(axis=1)
        z=int(a.max())
        k=len(w)
        assert z<=758623*3**k
        assert sum(map(int,a))==sum(scores)*3**k
        if k>=10:
            assert z<183000*3**k
        boxes.append(["".join(str(i+1) for i in w),z,sum(int(x)**2 for x in a)])
    assert max(z for w,z,h in boxes if len(w)==10)==10776619919
    assert len(boxes)==192
    # Arithmetic used in the proof, all denominators divide a power of three.
    u=3**12
    assert 758623*183000<373000**2
    assert 373000+144*3**4+6+12<4*u//5
    s=3**12*80*8*80*728//4
    assert 3**22*2**27>5*(2*2**54+5000*s)
    # Formula (8) for p>=5, y=2500, D<=625, M>=5000.
    assert 5*625**4*2<2500**4 and 2*4<3*4**4
    answer=dict(cosets=len(fr),involutions=len(W),
                energy=sorted(Counter(scores).items()),words=sorted(boxes))
    print("Triality, positions",len(fr),"involutions",len(W),"sum",sum(scores),
          "min",min(scores),"max",max(scores))
    print("Averaged maxima before division by 3^k",
          [max(z for w,z,h in boxes if len(w)==k) for k in range(13)])
    Path("triality.json").write_text(json.dumps(answer,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
