"""Root-kernel union bounds and the triality regular element count."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from weyl import *
from itertools import combinations
@cache
def roots(g,short=True):
    C=cartan(g)
    n=C.rows
    r=[eye(n)[:,n-1 if short else 0]]
    for a in r:
        for j in range(n):
            s=a-eye(n)[:,j]*(C[j,:]*a)[0]
            if s not in r:r.append(s)
    assert len(r)==(6 if g=='G2' else 24)
    return Matrix.hstack(*r)

def checks(g,q,short=True,parity=1):
    R=roots(g,short)
    n=R.rows
    m=2 if g=='G2' else 1
    ans=F(0);total=F(0)
    for i,(w,es,A) in enumerate(weyl(g)):
        u=db[g][i][2]
        if g=='G2':
            if sum(x==(2 if short else 1) for x in u)%2!=parity:continue
        else:
            p=[0,1,2]
            for j in u:
                for a in ([j] if j else [1,2,3,4]):
                    if not short:a=5-a
                    if a>2:p[a-3],p[a-2]=p[a-2],p[a-3]
            if any(x==j for j,x in enumerate(p)):continue
        total+=w
        B=(q*A-eye(n)).inv()*R*m
        kernels=defaultdict(list)
        loss=F(0)
        for j in range(B.cols):
            v=B[:,j]
            d=lcm(*(int(b.q) for b in v))
            h=tuple(int(b*d)%d for b in v)
            assert gcd(d,*h)==1
            if any(all((h[k]*y[l]-h[l]*y[k])%d==0 for k,l in combinations(range(n),2)) for y in kernels[d]):continue
            kernels[d].append(h)
            loss+=F(1,d)
        ans+=w*max(0,1-loss)
    assert total==(F(1,2) if g=='G2' else F(1,3))
    return ans

def triality(q):
    R=roots('3D4')
    value=F(0)
    for w,ds,A in weyl('3D4'):
        if 1 in ds or 2 in ds:continue
        X=q*A-eye(4)
        M=abs(int(X.det()))
        B=X.inv().T*M
        gen=[tuple(int(b) for b in B[:,j]) for j in range(4)]
        tor=[(0,)*4];seen=set(tor)
        for v in tor:
            for h in gen:
                a=tuple((x+y)%M for x,y in zip(v,h))
                if a not in seen:seen.add(a);tor.append(a)
        assert len(tor)==M
        good=sum(all(int(x)%M!=0 for x in Matrix([v])*R) for v in tor)
        print('triality regular',q,ds,w,good,M)
        value+=w*F(good,M)
    return value

def projection_checks():
    bounds={}
    for g,a,b,N in [('G2',7,32,12),('F4',3,150,24)]:
        tail=F(1,2 if g=='G2' else 3)*(1-F(N,b-1))
        assert tail>T
        for parity in ([0,1] if g=='G2' else [1]):
            vs=[(checks(g,q,s,parity),q,s) for q in range(a,b) if is_prime_power(q) for s in [False,True]]
            print(g,'parity',parity,len(vs),'min',min(vs),'tail',tail)
            assert min(vs)[0]>T
            bounds[g,parity]=min(tail,min(vs)[0])
    v=triality(3)
    print('triality regular total',v)
    assert v>T
    bounds['3D4',3]=v
    return bounds
if __name__=='__main__':projection_checks()
