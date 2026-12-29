"""Local tests for the orientation and the two-block exception of linear_cyclic.md.
All operations use exact finite fields. No external packages."""
from check_rank_two import Field,eye
from check_companions import tc,krylov,pmul
from collections import Counter
from itertools import product
from math import gcd
from random import Random

rng=Random(19120431)
stats=Counter()

def det(f,M):
    X=[list(a) for a in M]
    n=len(X)
    d=1
    for i in range(n):
        k=next((s for s in range(i,n) if X[s][i]),None)
        if k is None:return 0
        if k!=i:d=f.N[d]
        X[i],X[k]=X[k],X[i]
        d=f.M[d][X[i][i]]
        t=f.I[X[i][i]]
        for j in range(i+1,n):
            if X[j][i]:
                a=f.N[f.M[t][X[j][i]]]
                X[j]=[f.A[v][f.M[a][w]] for v,w in zip(X[j],X[i])]
    return d

def tr(X):
    return list(map(list,zip(*X)))

def scale_matrix(M,f,i,b):
    """Diag(1,...,b,...,1) M Diag(1,...,b^-1,...,1)."""
    X=[list(x) for x in M]
    X[i]=[f.M[b][v] for v in X[i]]
    for row in X:row[i]=f.M[f.I[b]][row[i]]
    return X

def orientation(f,n):
    # Construct a compressed corner S=N D with zero kernel block and a
    # one-dimensional invertible direct summand. T scales that summand.
    m=n-1
    val=lambda:rng.choice(f.F)
    nz=lambda:rng.choice(f.nz)
    U=[[0 if i>j or (i==0 and j) else nz() if i==j else val()
        for j in range(m-1)] for i in range(m-1)]
    while True:
        D=[[0]+row for row in U]+[[nz()]+[val() for _ in range(m-1)]]
        delta=f.I[det(f,D)]
        if det(f,f.sub(D,f.scale(delta,eye(m)))):break
    assert f.cyclic(D)
    S=[[0]*m]+D[:-1]
    p=[nz()]+[val() for _ in range(m-1)]
    M=[row+[val()] for row in S]+[p+[val()]]
    M[0][-1]=1
    M[0][-1]=f.I[det(f,M)]
    assert det(f,M)==1
    # Pick a cyclic target, using (t-1)^n whenever it splits.
    g=(1,)
    for _ in range(n):g=pmul(f,g,(f.N[1],1))
    if gcd(n,f.q-1)==1:
        g=(g[0],)+tuple(val() for _ in range(n-1))+(1,)
    Inv=f.inv(D)
    basisdet=set()
    firstR=None
    for t in f.nz:
        coord=scale_matrix(M,f,1,f.I[t])
        assert [u[:-1] for u in coord[:-1]]==S
        r=f.mm([coord[-1][:-1]],Inv)[0]
        assert r[-1]
        if firstR is None:firstR=r[-1]
        assert firstR==r[-1]
        obs=[r[i:]+[0]*i for i in range(m)]
        b=f.mm(f.inv(obs),[[f.N[c]] for c in reversed(g[:m])])
        C=[[int(i==j+1) for j in range(m)]+b[i] for i in range(m)]+[r+[f.N[g[m]]]]
        assert krylov(f,C,n-1)==g
        H=f.mm(f.inv(C),coord)
        assert [a[:-1] for a in H[:-1]]==D
        assert H[-1]==[0]*m+[delta]
        C0=scale_matrix(C,f,1,t)
        H0=scale_matrix(H,f,1,t)
        assert f.mm(C0,H0)==M and det(f,C0)==det(f,H0)==1
        # Conjugator to the same full companion, measured in the fixed basis.
        rows=[eye(n)[-1]]
        for i in range(n-1):rows.append(f.mm(rows[-1:],C0)[0])
        assert f.mm(rows,C0)==f.mm(tc(f,g),rows)
        basisdet.add(det(f,rows))
        stats['oriented_products']+=1
        if gcd(n,f.q-1)>1:stats['split_cyclic_targets']+=1
    assert basisdet==set(f.nz)
    stats['full_determinant_sets']+=1

def exceptional(f,k):
    n=2*k
    g=(1,)+tuple(rng.choice(f.F) for _ in range(n-1))+(1,)
    G=tr(tc(f,g))
    root=[z for z in f.nz if f.power(z,n)==1]
    for parity in (0,1):
        forms=set()
        projected=set()
        for b in f.F:
            for col in product(f.F,repeat=k):
                B=eye(k)
                B[-1][0]=b
                for i,a in enumerate(col): B[i][-1]=a
                d=det(f,B)
                if not d or f.logs[d]%2!=parity:continue
                X=eye(n)
                for i,row in enumerate(B):X[i][k:]=row
                C=f.mm(G,X)
                h=krylov(f,tr(C),0)
                assert h not in forms
                forms.add(h)
                projected.add(min(tuple(f.M[c][f.power(z,n-i)] for i,c in enumerate(h)) for z in root))
                stats['quadratic_products']+=1
        assert len(forms)==f.q**k*(f.q-1)//2
        assert len(projected)*len(root)>=len(forms)
        assert len(projected)>5 or (n,f.q)==(4,3)
        stats['quadratic_menus']+=1

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for q in (3,4,5,7,8,9,11):
        f=Field(q)
        for n in range(4,12):
            for j in range(7):orientation(f,n)
        if q%2:
            for k in (2,3):
                exceptional(f,k)
        print("verified q",q,flush=True)
    print(dict(stats))
    print("Cyclic factorization and exceptional quadratic checks passed")
