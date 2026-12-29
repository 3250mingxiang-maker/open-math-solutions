"""Check the saved class-product arrows from scratch with integer arithmetic.
Class coverage and inequivalence are verified separately by matrix_classes.cpp.
"""
from functools import lru_cache
from pathlib import Path

CASES = [
    ("PSp4(3)", 4, 3, 25920, 20),
    ("PSp4(4)", 4, 4, 979200, 27),
    ("Sp6(2)", 6, 2, 1451520, 30),
    ("PSp4(5)", 4, 5, 4680000, 34),
    ("G2(3)", 7, 3, 4245696, 23),
    ("PSL4(3)", 4, 3, 6065280, 29),
    ("PSL5(2)", 5, 2, 9999360, 27),
    ("PSU4(3)", 4, 9, 3265920, 20),
    ("PSU5(2)", 5, 4, 13685760, 47),
]

def replay(f, name, n, q, order, k):
    assert f.readline().split() == [name, str(order), str(k)]
    def times(x,y):
        if q==4: return (x+y-2)%3+1 if x and y else 0
        assert q==9
        a,b=x%3,x//3
        c,d=y%3,y//3
        return (a*c-b*d)%3+3*((a*d+b*c)%3)
    def plus(x,y):
        if q==4: return x^y
        return (x%3+y%3)%3+3*((x//3+y//3)%3)
    def neg(x):
        return x if q==4 else times(2,x)
    def bar(x):
        return times(x,x) if q==4 else x%3+3*((-int(x//3))%3)
    def dot(x,y):
        if q==9:
            a=b=0
            for u,v in zip(x,y,strict=True):
                a+=(u%3)*(v%3)-(u//3)*(v//3)
                b+=(u%3)*(v//3)+(u//3)*(v%3)
            return a%3+3*(b%3)
        if q==4:
            # F4 as 0,1,a,a^2, with a^2=a+1.
            z=0
            for a,b in zip(x,y,strict=True):
                if a and b:
                    z ^= (a+b-2)%3+1
            return z
        return sum(a*b for a,b in zip(x,y,strict=True))%q
    def mv(A,x):
        return tuple(dot(r,x) for r in zip(*A))
    def mm(A,B):
        rows=tuple(zip(*A))
        return tuple(tuple(dot(r,c) for r in rows) for c in B)
    def form(x,y):
        if q==4:
            return dot(x,tuple(y[i^1] for i in range(n)))
        return sum(x[j]*y[j+1]-x[j+1]*y[j] for j in range(0,n,2))%q
    # Traceless Zorn coordinates (a,u,v) with diagonal (a,-a).
    def cross(x,y):
        return [(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3])%3 for i in range(3)]
    def zorn(x,y):
        a,b=x[0],y[0]
        u,v=x[1:4],x[4:7]
        w,z=y[1:4],y[4:7]
        s,t=a*b+dot(u,z),a*b+dot(v,w)
        uz,uw=cross(v,z),cross(u,w)
        return (2*(s+t)%3,tuple(c%3 for c in [2*(s-t)]+
            [a*w[i]-b*u[i]-uz[i] for i in range(3)]+
            [b*v[i]-a*z[i]+uw[i] for i in range(3)]))
    eye=tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
    @lru_cache(None)
    def decode(cols):
        assert len(cols)==n and all(0<=a<q**n for a in cols)
        A=tuple(tuple((a//(q**i))%q for i in range(n)) for a in cols)
        if name=="G2(3)":
            for i in range(7):
                for j in range(7):
                    a,b=zorn(eye[i],eye[j])
                    assert (a,mv(A,b))==zorn(A[i],A[j])
            # Check invertibility, also following from norm preservation.
            J=lambda x,y: (x[0]*y[0]+2*(dot(x[1:4],y[4:])+dot(y[1:4],x[4:])))%3
            assert all(J(x,y)==J(eye[i],eye[j]) for i,x in enumerate(A) for j,y in enumerate(A))
        elif name.startswith("PSU"):
            assert all(dot(x,tuple(map(bar,y)))==int(i==j)
                       for i,x in enumerate(A) for j,y in enumerate(A))
            a=[list(c) for c in A]; det=1
            for i in range(n):
                j=next(j for j in range(i,n) if a[j][i])
                if i!=j:
                    a[i],a[j]=a[j],a[i];det=neg(det)
                det=times(det,a[i][i])
                inv=next(t for t in range(1,q) if times(t,a[i][i])==1)
                for j in range(i+1,n):
                    coeff=neg(times(a[j][i],inv))
                    a[j]=[plus(z,times(coeff,b)) for z,b in zip(a[j],a[i])]
            assert det==1
        elif name.startswith("PSL"):
            # Exact elimination in the prime field.
            a=[list(c) for c in A]; det=1
            for i in range(n):
                j=next(j for j in range(i,n) if a[j][i])
                if i!=j:
                    a[i],a[j]=a[j],a[i]; det=-det
                det=det*a[i][i]%q
                for j in range(i+1,n):
                    b=a[j][i]*pow(a[i][i],-1,q)
                    a[j]=[(z-b*w)%q for z,w in zip(a[j],a[i])]
            assert det==1
        else:
            assert all(form(x,y)==form(eye[i],eye[j]) for i,x in enumerate(A) for j,y in enumerate(A))
        return A
    def same(A,B):
        if name=="PSU4(3)":
            return any(all(a==times(t,b) for u,v in zip(A,B) for a,b in zip(u,v)) for t in (1,2,3,6))
        return A==B or (q%2==1 and n%2==0 and name.startswith("P") and
                        all((a+b)%q==0 for u,v in zip(A,B) for a,b in zip(u,v)))
    reps=[]; sizes=[]
    for _ in range(k):
        size,*cols=map(int,f.readline().split())
        assert size>0 and order%size==0
        sizes.append(size); reps.append(decode(tuple(cols)))
    assert reps[0]==eye and sizes[0]==1 and sum(sizes)==order
    assert all(not same(x,y) for i,x in enumerate(reps) for y in reps[i+1:])
    for c,C in enumerate(reps):
        assert f.readline().split()==["target",str(c)]
        src=[]
        for j,Y in enumerate(reps):
            i,*row=map(int,f.readline().split())
            assert 0<=i<k and len(row)==3*n
            x,g,h=(decode(tuple(row[a:a+n])) for a in range(0,3*n,n))
            assert same(mm(x,g),mm(g,reps[i]))
            assert same(mm(mm(x,C),h),mm(h,Y))
            src.append(i)
        assert sorted(src)==list(range(k))
    print(f"{name:9}  order {order:8}  classes {k}  checked {k*k:4} rows")
    return k*k

if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions required")
    with Path(__file__).with_name("matrix_witnesses.txt").open(encoding="ascii") as f:
        count=sum(replay(f,*case) for case in CASES)
        assert not f.read().strip()
    print("rows",count,"targets",sum(c[-1] for c in CASES))
