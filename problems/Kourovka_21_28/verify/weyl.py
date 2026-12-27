if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from signed import *
from pathlib import Path
import json
from sympy import Matrix,eye,zeros,cyclotomic_poly,symbols,ZZ,Poly
from sympy.matrices.normalforms import smith_normal_form
from itertools import product
db=json.loads(Path(__file__).resolve().with_name('weyl.json').read_text())
x=symbols('x')
def dettype(A):
    poly=A.charpoly(x).as_poly()
    ds=[]
    for e in range(1,31):
        p=Poly(cyclotomic_poly(e,x),x,domain=ZZ)
        while poly.rem(p).is_zero:
            ds.append(e)
            poly=poly.exquo(p)
    assert poly.as_expr()==1
    return tuple(ds)

def cartan(g):
    n=int(g[-1])
    C=2*eye(n)
    if g in ('3D4','E6','2E6','E7','E8'):
        for i,j in [(0,2),(1,2 if g=='3D4' else 3)]+[(i,i+1) for i in range(2,n-1)]:
            C[i,j]=C[j,i]=-1
    else:
        for i in range(n-1):C[i,i+1]=C[i+1,i]=-1
        if n==4:C[2,1]=-2
        else:C[1,0]=-3
    return C

@cache
def weyl(g):
    n=int(g[-1]);C=cartan(g)
    rg=eye(n)
    if g=='3D4':rg=rg[:,[3,0,2,1]]
    if g=='2F4':rg=rg[:,::-1]*Matrix.diag(2,2,1,1)
    if g=='2E6':rg=-rg
    recs=db[g if g!='2E6' else 'E6']
    size=sum(c for c,o,w in recs)
    assert size=={'G2':12,'F4':1152,'2F4':1152,'3D4':192,'E6':51840,'2E6':51840,'E7':2903040,'E8':696729600}[g]
    result=[]
    for c,o,w in recs:
        A=eye(n)
        for i in w:
            for j in ([i-1] if i else list(range(n))[::-1] if g=='E7' else range(n)):
                A=A-A[:,j]*C[j,:]
        W=A*rg
        if g=='2F4':
            assert W**o==eye(n)*2**(o//2)
            typ=()
        else:
            typ=dettype(W)
            if g!='2E6': assert lcm(*typ)==o,(g,w,o,typ)
        result.append((F(c,size),typ,W))
    return result

def prim(g,allow,base=3):
    v=F(0)
    for w,es,A in weyl(g):
        r=prod(firstprime(d) for d in set(es) if d>=base and d not in allow)
        v+=w*(1-F(1,r))
    return v
@cache
def structure(g,q):
    a=[]
    for w,es,W in weyl(g):
        X=(isqrt(q//2) if g=='2F4' else q)*W-eye(W.rows)
        D=smith_normal_form(X,domain=ZZ)
        cyc=tuple(abs(int(d)) for d in D.diagonal() if abs(d)>1)
        if g!='2F4': assert prod(cyc)==prod(cyclo(q,e) for e in es)
        a.append((w,cyc))
    return a
def exc(g,q,orderset):
    a=Counter()
    for m in reduce_list(orderset):
        for d,b in list(a.items()):a[gcd(d,m)]-=b
        a[m]+=1
    v=sum(w*(1-sum(b*F(prod(gcd(d,c) for c in cyc),prod(cyc)) for d,b in a.items() if b)) for w,cyc in structure(g,q))
    assert 0<=v<=1
    return v
@cache
def cyclic(g):
    result=[]
    for w,es,A in weyl(g):
        n=A.rows
        if len(es)!=len(set(es)):continue
        powers=[eye(n)]
        for i in range(1,n):powers.append(A*powers[-1])
        for j in range(n):
            if abs(Matrix.hstack(*(P[:,j] for P in powers)).det(method='domain-ge'))==1:
                result.append((w,es))
                break
    return result
if __name__=='__main__':
 for g in db:
    if g=='2F4':
        print(g,structure(g,8))
        continue
    es=sorted({d for w,ds,A in weyl(g) for d in ds})
    print(g,[(d,round(float(sum(w for w,ds,A in weyl(g) if d in ds)),4)) for d in es])
    if g not in ['E8','E7']:print([(str(w),ds) for w,ds,A in weyl(g)])
    print('threshold',[(d,compact(prim(g,list(range(1,d+1))))) for d in es if d>2])
