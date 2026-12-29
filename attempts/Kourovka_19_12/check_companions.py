"""Round 4. Exact companion products, restriction to the image, and
parameter recovery in arbitrary characteristic. No external packages."""
from itertools import product
from collections import Counter
from random import Random
from check_rank_two import Field,eye
from check_unipotent import parts

rng=Random(191204)
tot=Counter()

def randpoly(f,d):
    return (rng.choice(f.nz),)+tuple(rng.choice(f.F) for _ in range(d-1))+(1,)

def trim(out):
    while out and not out[-1]:
        out.pop()
    return tuple(out)

def pmul(f,p,g):
    tmp=[0]*(len(p)+len(g)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(g):
            tmp[i+j]=f.A[tmp[i+j]][f.M[a][b]]
    return trim(tmp)

def add(f,p,q,coef=1):
    t=list(p)+[0]*max(0,len(q)-len(p))
    for i,b in enumerate(q):
        t[i]=f.A[t[i]][f.M[coef][b]]
    return trim(t)

def divmod_poly(f,p,g):
    v=list(p)
    ans=[0]*(len(p)-len(g)+1)
    while len(v)>=len(g):
        i=len(v)-len(g)
        b=f.M[v[-1]][f.I[g[-1]]]
        ans[i]=b
        for j,a in enumerate(g):
            v[i+j]=f.A[v[i+j]][f.N[f.M[b][a]]]
        while v and not v[-1]:
            v.pop()
    return tuple(ans),tuple(v)

def diag(mats):
    n=sum(map(len,mats))
    x=[[0]*n for _ in range(n)]
    k=0
    for a in mats:
        for i,row in enumerate(a):
            x[k+i][k:k+len(a)]=row
        k+=len(a)
    return x

def tc(f,p):
    d=len(p)-1
    x=[[int(j==i+1) for j in range(d)] for i in range(d)]
    x[-1]=[f.N[v] for v in p[:-1]]
    return x

def krylov(f,y,j):
    """Check cyclicity and extract the full polynomial by row elimination."""
    n=len(y)
    v=[int(a==j) for a in range(n)]
    rows=[]
    for _ in range(n):
        rows.append(v)
        v=f.mm([v],y)[0]
    piv,sol=f.reduce([list(col)+[f.N[v[i]]] for i,col in enumerate(zip(*rows))])
    assert piv==list(range(n)), (f.q,y,j,piv)
    return tuple(r[-1] for r in sol)+(1,)

def random_hess(f,r):
    ds=rng.choice(list(parts(r,r)))
    mats=[list(map(list,zip(*tc(f,randpoly(f,d))))) for d in ds]
    return diag(mats)

def all_hess(f,r):
    loc=[(i,j) for i in range(r) for j in range(r) if i<=j+1]
    for z in product(f.F,repeat=len(loc)):
        a=[[0]*r for _ in range(r)]
        for (i,j),c in zip(loc,z):
            a[i][j]=c
        if f.rank(a)==r:
            yield a

def merge_menu(f,ps,u,exhaust):
    """Use the matrix, not a polynomial determinant, to obtain each top."""
    r=len(u)
    ds=[len(p)-1 for p in ps]
    L=sum(ds[:r])
    n=sum(ds)
    x=diag([tc(f,p) for p in ps])
    inv=f.inv(x)
    offs=[sum(ds[:j]) for j in range(r+1)]
    ends=[k-1 for k in offs[1:]]
    base=[row[:] for row in x]
    for i,h in enumerate(ends):
        base[h]=[0]*n
        for j,p in enumerate(ps[:r]):
            base[h][offs[j]]=f.N[f.M[ps[i][0]][u[i][j]]]
            if i==j+1 and not u[i][j]:
                base[h][offs[j]+1]=f.N[1]
    base[ends[0]][L]=1
    free=[offs[j]+k for j in range(r) for k in range(1,ds[j])]
    assert len(free)==L-r
    if exhaust:
        choices=product(f.F,repeat=len(free))
    else:
        zero=(0,)*len(free)
        choices=[zero]+[zero[:i]+(1,)+zero[i+1:] for i in range(len(free))]
    seen=set()
    polys=[]
    for t in choices:
        y=[row[:] for row in base]
        for j,b in zip(free,t):
            y[ends[0]][j]=f.N[b]
        z=f.mm(inv,y)
        dev=f.sub(z,eye(n))
        assert f.rank(dev)==r
        assert all(not any(row) for i,row in enumerate(dev) if i not in offs[:r])
        assert [[z[i][j] for j in offs[:r]] for i in offs[:r]]==u
        top=krylov(f,y,offs[r-1])
        Q,rem=divmod_poly(f,top,ps[-1])
        assert not rem and Q[0] and len(Q)==L+1
        assert Q not in seen
        seen.add(Q)
        polys.append(Q)
        tot["merged_matrices"]+=1
    assert len({p[0] for p in seen})==1
    if exhaust:
        assert len(seen)==f.q**(L-r)
        # A linear or quadratic irreducible can be the specified forbidden prime.
        gs=[(a,1) for a in f.nz]
        gs.extend((a,b,1) for a in f.nz for b in f.F
                  if all(f.A[a][f.M[z][f.A[b][z]]] for z in f.F))
        for g in gs:
            assert f.q*sum(not divmod_poly(f,p,g)[1] for p in seen)<=len(seen)
            tot['exclusions']+=1
        tot['full_menus']+=1
    else:
        # Independent differences give all affine choices and check cofactor degrees.
        diff=[add(f,v,polys[0],f.N[1]) for v in polys[1:]]
        degs=[len(p)-1 for p in diff]
        assert len(set(degs))==len(degs) and min(degs)>0
        shift=0
        pred=[]
        for i,d in enumerate(ds[:r]):
            pred.extend(sum(ds[i+1:r])+shift+j for j in range(1,d))
            if i+1<r and not u[i+1][i]:
                shift+=1
        assert degs==pred
        assert sum(bool(v) for v in diff[-1])==1
        tot['basis_menus']+=1
    tot['nonidentity_det']+=int(polys[0][0]!=prod_constants(f,ps[:r]))
    tot['fixed_space_on_image']+=int(f.rank(f.sub(u,eye(r)))<r)

def prod_constants(f,ps):
    v=1
    for p in ps:
        v=f.M[v][p[0]]
    return v

def substituted(f,p,z):
    # Monic normalization of z(1-p/p(0)).
    inv=f.N[f.I[p[0]]]
    g=add(f,(1,),p,inv)
    ans=()
    for v in reversed(z):
        ans=add(f,pmul(f,ans,g),(v,))
    return tuple(f.M[c][f.I[ans[-1]]] for c in ans)

def substitution_tests(f):
    for deg in range(1,6):
        for power in range(1,6):
            for _ in range(7):
                p=randpoly(f,deg)
                z=randpoly(f,power)
                B=diag([tc(f,p)]*power)
                x=eye(len(B))
                for i,row in enumerate(tc(f,z)):
                    for j,c in enumerate(row):
                        x[i*deg][j*deg]=c
                y=f.mm(B,x)
                real=krylov(f,y,0)
                assert real==substituted(f,p,z)
                assert f.rank(f.sub(y,B))==f.rank(f.sub(tc(f,z),eye(power)))
                tot["substitution_products"]+=1
    # Exhaust all monics of degrees through three (including repeated roots)
    # for a fixed P per degree, testing unique recovery and central scaling.
    for deg in range(1,5):
        p=(1,)+(0,)*(deg-1)+(1,)
        for power in (1,2,3):
            vals={}
            for c in product(f.F,repeat=power):
                if c[0]==0: continue
                z=c+(1,)
                y=substituted(f,p,z)
                assert y not in vals
                vals[y]=z
                for a in f.nz:
                    if f.power(a,deg)==1:
                        assert all(not v or f.power(a,len(y)-1-i)==1 for i,v in enumerate(y))
                        tot["scalar_invariance"]+=1
            assert len(vals)==(f.q-1)*f.q**(power-1)
            tot["decoded_polynomials"]+=len(vals)

def test(f):
    if f.q in (2,3):
        # Every invertible upper Hessenberg action of size 3 over F2 and F3.
        # Every parameter is tried over F2. In the larger field use the
        # basis and an exhaustive subcollection of complete menus.
        for i,u in enumerate(all_hess(f,3)):
            ps=[randpoly(f,2) for _ in range(3)]+[randpoly(f,1)]
            merge_menu(f,ps,u,f.q==2 or i%53==0)
            tot["exhaustive_actions"]+=1
    for r in range(3,8):
        for _ in range(6):
            ds=sorted((rng.randrange(2,5) for _ in range(r)),reverse=True)
            j=rng.randrange(1,ds[-1]+1)
            ps=[randpoly(f,d) for d in ds]+[randpoly(f,j)]
            merge_menu(f,ps,random_hess(f,r),False)
    for _ in range(2):
        ps=[randpoly(f,2) for _ in range(4)]
        merge_menu(f,ps,random_hess(f,3),True)
    substitution_tests(f)
    print("verified q",f.q,flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    for q in (2,3,4,5,7,8,9,11):
        test(Field(q))
    print(dict(tot))
    print("All companion and substitution checks passed")
