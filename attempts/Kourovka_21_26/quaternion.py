"""Quaternion positions for §§67–72. All field operations are exact."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import product
from pathlib import Path
import json

import numpy as np


def models(r):
    eye=np.eye(2,dtype=np.int64)
    i=np.array([[0,-1],[1,0]],dtype=np.int64)%r
    u,v=next((u,v) for u,v in product(range(r),repeat=2) if (u*u+v*v+1)%r==0)
    j=np.array([[u,v],[v,-u]],dtype=np.int64)%r
    h=(i-j)%r
    t=(-eye+i+j+i@j)*pow(2,-1,r)%r
    for x in (i,j,i@j%r):
        assert (x@x%r==(-eye)%r).all()
    assert (t@t@t%r==eye).all()
    return eye,i,j,h,t


def orbits(images):
    # Generator permutations on a finite domain. Positive words suffice.
    n=images.shape[1]
    assert np.all(np.sort(images,axis=1)==np.arange(n))
    index=[-1]*n
    parts=[]
    for p in range(n):
        if index[p]!=-1:
            continue
        path=[p]
        index[p]=len(parts)
        for x in path:
            for y in images[:,x]:
                if index[y]==-1:
                    path.append(int(y))
                    index[y]=len(parts)
                else:
                    assert index[y]==len(parts)
        parts.append(sorted(path))
    assert sum(map(len,parts))==n
    return parts,np.asarray(index)


def matrix_actions(q,d):
    eye,i,j,h,t=models(q)
    rank=2**d
    # List projective points in lexicographic order.
    blocks=[]
    for n in range(rank):
        b=np.zeros((q**n,rank),dtype=np.int64)
        b[:,rank-1-n]=1
        if n:
            b[:,rank-n:]=np.arange(q**n)[:,None]//(q**np.arange(n)[::-1])%q
        blocks.append(b)
    pts=np.concatenate(blocks)
    assert len(pts)*(q-1)==q**rank-1
    digits=q**np.arange(rank,dtype=np.int64)[::-1]
    codes=pts@digits
    assert np.all(codes[1:]>codes[:-1])
    table=np.array([0]+[pow(y,-1,q) for y in range(1,q)])
    def act(g):
        v=pts@g%q
        inv=table[v[np.arange(len(pts)),np.argmax(v!=0,axis=1)]]
        y=(v*inv[:,None]%q)@digits
        a=np.searchsorted(codes,y)
        assert (codes[a]==y).all()
        return a
    def placed(k,g):
        return np.kron(np.kron(np.eye(2**k,dtype=np.int64),g),
                       np.eye(2**(d-1-k),dtype=np.int64))
    # The first two tensor factors may be interchanged.
    swap=np.eye(rank,dtype=np.int64).reshape(2,2,rank//4,rank).swapaxes(0,1).reshape(rank,rank)
    inner=np.asarray([act(placed(k,g)) for k in range(d) for g in (i,j)])
    outer=np.asarray([act(placed(k,h)) for k in range(d)]+[act(swap)])
    rot=np.asarray([act(placed(k,t)) for k in range(d)])
    return pts,inner,outer,rot


def projective(q,d):
    pts,inner,outer,rot=matrix_actions(q,d)
    group=np.concatenate((inner,outer))
    parts,index=orbits(group)
    assert len(parts)==1+index.max()
    bound=8**d*2
    assert all(bound%len(p)==0 for p in parts)
    result=sorted(Counter(map(len,parts)).items())
    if (q,d)==(5,3):
        assert bound==1024 and dict(result)[bound]==52
    if d==2 and q in (11,13,17,19,23):
        assert bound==128 and dict(result)[bound]=={11:4,13:8,17:20,19:34,23:64}[q]
    return [q,d,result]


def edge_labels(q):
    pts,inner,outer,rot=matrix_actions(q,2)
    parts,index=orbits(inner)
    free=[p for p in parts if len(p)==16]
    def transport(g):
        target=[]
        for p in free:
            t={int(index[g[i]]) for i in p}
            assert len(t)==1
            target.append(free.index(parts[t.pop()]))
        return target
    L,R,S=map(transport,outer)
    # Each R-word describes the two endpoint bits. The Z-words use
    # their sum as a single bit. Verify the generator identities.
    z=next(i for i in range(len(free)) if S[i]==i and L[i]==R[i]!=i and S[L[i]]==L[i])
    b=next(i for i in range(len(free)) if S[i]==i and len({i,L[i],R[i],L[R[i]]})==4)
    six=[b,L[b],R[b],L[R[b]],z,L[z]]
    assert len(set(six))==6
    for g,action in [(L,[1,0,3,2,5,4]),(R,[2,3,0,1,5,4]),(S,[0,2,1,3,4,5])]:
        assert [six.index(g[k]) for k in six]==action
    # All projective group elements lift with the same action modulo
    # scalar labels. Test the binary join for the resulting eight maps.
    signed=[]
    for a,b,c in product(range(2),repeat=3):
        x=[0,1,2,3,4,5]
        for e,g in zip((a,b,c),([1,0,3,2,5,4],[2,3,0,1,5,4],[0,2,1,3,4,5])):
            if e:
                x=[g[i] for i in x]
        signed.append(x)
    assert len(set(map(tuple,signed)))==8
    enc=[{i,4} for i in range(4)]+[{0,3},{1,2}]
    for g in signed:
        for i,j in product(range(6),repeat=2):
            if {g[x] for x in enc[i]}==enc[j]:
                assert g[i]==j
    # The chosen rotations and interchanges normalize the inner group.
    for g in np.concatenate((outer,rot)):
        assert all(len({int(index[g[x]]) for x in p})==1 for p in parts)
    e,_,_,_,t=models(q)
    powers=[e,t,t@t%q]
    muls=[1] if q==5 else [1,2,4]
    full=np.array(list(product(range(q),repeat=4)),dtype=np.int64)
    bad=np.zeros(len(full),dtype=bool)
    for i,j,x in product(range(3),range(3),muls):
        if (i,j,x)!=(0,0,1):
            bad |= np.all(full@(x*np.kron(powers[i],powers[j]))%q==full,axis=1)
    assert int(bad.sum())=={5:49,7:241}[q]
    stats=[]
    for s in six:
        vs=(pts[free[s]][None,:,:]*np.arange(1,q)[:,None,None]%q).reshape(-1,4)
        deltas=(full[bad][:,None,:]-vs[None,:,:])%q
        bks=np.bincount((deltas@np.array([q**3,q**2,q,1])).ravel(),minlength=q**4)
        stats.append(int(len(vs)-bks.max()))
    assert min(stats)>=54
    return dict(field=q,points=len(pts),inner=sorted(Counter(map(len,parts)).items()),
                six=six,minima=stats)


def planes(r,f):
    q=r**f
    E,i,j,h,t=models(r)
    base=np.eye(f,dtype=np.int64)
    m=(q-1)&(1-q)
    b=next(x for x in range(1,r) if pow(2*x*x,(r-1)&(1-r),r)==1)
    generators=[np.kron(y,base) for y in (i,j,b*h%r)]
    def power(A,n):
        B=base
        for _ in range(n):
            B=B@A%r
        return B
    if f==2:
        d=next(x for x in range(2,r) if pow(x,(r-1)//2,r)==r-1)
        # F_(r^2) = F_r[z], z^2=d
        field=[np.array([[x,y],[d*y,x]])%r for x,y in product(range(r),repeat=2)]
        frob=np.diag([1,r-1,1,r-1])
    else:
        assert f==1
        field=[np.array([[x]],dtype=np.int64) for x in range(r)]
    T=next(M for M in field if np.array_equal(power(M,m//2),-base%r))
    generators.append(np.kron(E,T))
    V=np.array(list(product(range(r),repeat=2*f))[1:],dtype=np.int64)
    vec=r**np.arange(2*f)[::-1]
    def images(gs):
        return np.asarray([(V@g%r)@vec-1 for g in gs])
    linear,index=orbits(images(generators))
    assert all((8*m)%len(p)==0 for p in linear)
    if f==2:
        generators.append(frob)
        ff=images([frob])[0]
        assert np.all(ff[ff]==np.arange(len(ff)))
        assert all(len({int(index[ff[k]]) for k in p})==1 for p in linear)
    full,_=orbits(images(generators))
    assert all((f*8*m)%len(p)==0 for p in full)
    counts=Counter(map(len,full))
    assert counts[8*m*f]=={7:3,13:3,25:2,49:3}[q]
    # In the full free orbits, use one linear orbit as label.
    # At 25, there are two pairs interchanged by the field involution.
    good=[p for p in linear if len(p)==8*m and (f==1 or ff[p[0]] not in p)]
    assert len(good)==f*counts[8*m*f]
    # Check every shift for the two eigenlines of t.
    axes=np.zeros(len(V),dtype=bool)
    for a in field:
        axes |= np.all(V@(np.kron(t,base)-np.kron(E,a))%r==0,axis=1)
    lost=np.vstack([V[axes],np.zeros(2*f,dtype=np.int64)])
    assert len(lost)==2*q-1
    minima=[]
    selected=full if q==49 else good
    for p in selected:
        if q==49 and len(p)!=256:
            continue
        slot=((lost[:,None,:]-V[p][None,:,:])%r@vec)
        hits=np.bincount(slot.ravel(),minlength=q*q)
        minima.append(len(p)-int(hits.max()))
    if q!=7:
        assert min(minima)>9
    return dict(field=q,linear=sorted(Counter(map(len,linear)).items()),
                full=sorted(counts.items()),minima=minima)


def main():
    data=dict(
        positions=[projective(q,2) for q in (5,7,11,13,17,19,23)]+[projective(5,3)],
        graph=[edge_labels(5),edge_labels(7)],
        planes=[planes(*t) for t in [(7,1),(13,1),(5,2),(7,2)]])
    print("Quaternion blocks",data)
    Path("quaternion.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
