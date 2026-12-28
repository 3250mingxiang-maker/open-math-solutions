"""Independent arithmetic and GAP replay for the exceptional families.
No imports from other verification scripts. Use cyclotomic polynomials,
trial division, Cartan data from GAP and the complete small-group tables.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from ast import literal_eval
from collections import Counter
from copy import deepcopy
from csv import DictReader
from fractions import Fraction
from functools import cache
from math import prod, gcd
from pathlib import Path
import json

# type, dimension exponent, torus exponent, upper field (excluded),
# cyclotomic degrees with multiplicity.
DATA=[
 ("E8",248,8,16,[1]*8+[2]*8+[3]*4+[4]*4+[5,5]+[6]*4+[7,8,8,9,10,10,12,12,14,15,18,20,24,30]),
 ("E7",133,7,32,[1]*7+[2]*7+[3]*3+[4]*2+[5,6,6,6,7,8,9,10,12,14,18]),
 ("E6",78,6,32,[1]*6+[2]*4+[3]*3+[4,4,5,6,6,8,9,12]),
 ("2E6",78,6,32,[1]*4+[2]*6+[3]*2+[4,4,6,6,6,8,10,12,18]),
 ("F4",52,4,16,[1]*4+[2]*4+[3,3,4,4,6,6,8,12]),
 ("G2",14,2,256,[1,1,2,2,3,6]),
 ("3D4",28,4,32,[1,1,2,2,3,3,6,6,12]),
 ("2F4",26,2,32,[1,1,2,2,4,4,6,12]),
 ("2G2",7,1,2048,[1,2,6]),
 ("2B2",5,1,4096,[1,4])]
TABLE={a:(d,s,z,cycl) for a,d,s,z,cycl in DATA}


@cache
def phi(e):
    return sum(1 for t in range(1,e+1) if gcd(t,e)==1)


@cache
def cyclotomic(n,q):
    x=q**n-1
    for h in range(1,n):
        if n%h==0:
            x,t=divmod(x,cyclotomic(h,q))
            assert t==0
    return x


@cache
def divide(n):
    assert n>=1
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            out.append(p)
        else:
            p+=1 if p==2 else 2
    if n>1:
        out.append(n)
    return tuple(out)


def fields(a):
    for q in range(3,TABLE[a][2]):
        f=len(divide(q))
        r=divide(q)[0]
        if q!=r**f:
            continue
        if a in ("2B2","2F4","2G2") and (r!=(3 if a=="2G2" else 2) or f%2!=1 or f<3):
            continue
        yield q,r,f


def adj(a,q):
    d,s,_,cyc=TABLE[a]
    return q**((d-s)//2)*prod(cyclotomic(n,q) for n in cyc)


def parts(a,r,f):
    q=r**f
    D=adj(a,q)
    d,s,_,cyc=TABLE[a]
    diag=1
    if a=="E7" and r!=2:
        diag=2
    if (a=="2E6" and q%3==2) or (a=="E6" and q%3==1):
        diag=3
    S=D//diag
    B=f*{"E6":2,"2E6":2,"3D4":3,"G2":1+(r==3),"F4":1+(r==2)}.get(a,1)
    m=Counter()
    for n in cyc:
        m.update(divide(cyclotomic(n,q)))
    m[r]=f*((d-s)//2)
    assert D==prod(p**v for p,v in m.items())==S*diag
    Dp={p:p**v for p,v in m.items()}
    Sp={p:p**v for p,v in (m-Counter(divide(diag))).items()}
    Ap={p:p**v for p,v in (m+Counter(divide(B))).items()}
    assert prod(Ap.values())==B*D and prod(Sp.values())==S
    return S,diag,Sp,Dp,Ap


def estimate(a,q):
    d,s,Q,seq=TABLE[a]
    assert Q==q
    k=divide(Q).count(2)
    assert Q==1<<k
    center=3 if "E6" in a else 2 if a=="E7" else 1
    l=max(n*phi(i) for i,n in Counter(seq).items()) if a not in ("2B2","2G2") else 1
    c=2**{"E8":14,"E7":10,"E6":7,"2E6":7,"F4":7,"G2":2,
           "3D4":4,"2F4":5,"2G2":1,"2B2":1}[a]
    if s>1:
        assert (q-1)**s>=6*center*(q+1)**(s-1)
        # Reconstruct ordinary degree factors by descending subtraction
        # of the multiplicities of their divisors. Untwist E6 first.
        m=Counter(TABLE["E6"][3] if a=="2E6" else seq)
        degrees=[]
        for i in range(max(m),0,-1):
            degrees+=[i]*m[i]
            for j in range(1,i):
                if i%j==0:
                    m[j]-=m[i]
        assert all(p**j<=c for p,j in Counter(divide(prod(degrees))).items())
    M=c*(q+1)**l
    loss={"E8":112,"E7":54,"E6":32,"2E6":32,"F4":16,"G2":6,"3D4":16,
          "2F4":18,"2G2":4,"2B2":4}[a]
    fixed={"E8":124,"E7":67,"E6":52,"2E6":52,"F4":26,"G2":7,"3D4":14,
           "2F4":13,"2G2":3,"2B2":2}[a]
    # Scale by 4 q^dim throughout.
    available=(q-1)**s*q**(d-s)
    inner=q**(d-loss)
    if center>1:
        inner=2*center**2*(q+1)**s*(inner//q**s)
    elif a in ("G2","2F4","2G2","2B2"):
        inner*=2
    used=4*M**2*(inner*(1+d)*(1+k)+12*center*k*q**fixed)
    used+=144*center*k*(M*M+q**(d-s))
    assert available>used
    return [a,k,str(Fraction(available-used,4*q**d))]


def label(a,q,r,f,diag,b):
    s=TABLE[a][1]
    def split(v):
        return {"2E6":(v-1)**4*(v+1)**2,"3D4":(v-1)**2*(v*v+v+1)}.get(a,(v-1)**s)
    total=split(q)//diag
    assert diag*total==split(q)
    remove=[]
    if a=="3D4" and r==3:
        remove.append((q-1)**2)
    elif a=="2E6" and r==2:
        remove.append((q-1)**4)
    elif f%r==0:
        v=r**(f//r)
        remove.append(split(v))
        if a=="E6" and r==2:
            remove.append((v-1)**2*(q-1)**2)
    if a=="E6" and r==2:
        remove.append((q-1)**4)
    if a=="F4" and r==2 and f%2==1:
        remove.append((q-1)**2)
    loss=sum(remove)
    return [total,loss,max(0,-((loss-total)//b))]


def reciprocal(a,p,q,diag,S):
    if diag==p:
        j=TABLE[a][1]
        return Fraction(diag*q**{7:72,6:40}[j]*(q+1)**j,S)
    if p==2:
        lower={"E8":q**112,"E6":q**32,"2E6":(q-1)*q**31,"F4":q**16,
               "G2":q**8,"3D4":q**16,"2G2":(q-1)*q**3}[a]
        return Fraction(1,lower)
    if a in ("2B2","2G2"):
        return Fraction(2,q**(4 if a=="2B2" else 6))
    if a=="E6":
        return Fraction(1,q**32)
    exp={"E8":113,"E7":53,"2E6":31,"F4":29,"G2":5,"3D4":17,"2F4":17}[a]
    return Fraction(1,(q-1)*q**exp)


def field_components(a,r,f):
    q=r**f
    costs=Counter()
    if "E6" in a and r!=2:
        costs[2]=q**52
        if a=="E6" and f%2==0:
            costs[2]+=adj("2E6",r**(f//2))
    if a=="G2" and r==3 and f%2==1:
        costs[2]=q**3*(q-1)*(q**3+1)
    if a=="3D4" and r!=3:
        costs[3]=2*q**14
    for p in set(divide(f)):
        if p!=r and (a,p) not in [("3D4",3),("2E6",2)]:
            costs[p]+=adj(a,r**(f//p))
    return costs


def local(a,q,r,f,spin):
    S,diag,sp,dp,ap=parts(a,r,f)
    b=ap[r]//sp[r]
    U=sp[r]*ap[r]
    P=sorted(set(ap)-{r})
    M=max(sp.get(p,1)*ap[p] for p in P)
    lab=label(a,q,r,f,diag,b)
    cost=field_components(a,r,f)
    if "E6" in a and r!=2:
        cost[2]+=(diag-1)*q**52
    assert set(cost)<=set(P)
    I=O=Fraction(0)
    for p in P:
        m=dp.get(p,1)
        k=spin if (a,q,p)==("F4",3,2) else m-1
        I+=reciprocal(a,p,q,diag,S)*Fraction(k*k,p-1)
        O+=Fraction(m*m*cost[p],S)
    val=lab[-1]*U-6*max(U,M)
    key="all"
    if lab[-1]>1+(r==2):
        t=(lab[-1]-1-(r==2))*(U-6*M)
        if t>val:
            key,val="first",t
    margin=Fraction(val,S)-I-O
    assert (margin<=0)==(a=="G2" and q==3)
    return [a,q,*lab,U,M,str(I),str(O),key,str(margin)]


def gap_rows():
    data=Path("audit_exceptional.log").read_text(encoding="utf-8").splitlines()
    assert len(data)==10 and data[-1]=="exceptional checks passed"
    roots={}
    for line in data[:3]:
        x,y,n,txt=line.split(" ",3)
        assert (x,y)==("Root","rows")
        roots[n]=[[m,t,k] for (m,t),k in literal_eval(txt)]
    assert {n:sum(k for _,_,k in rows) for n,rows in roots.items()}=={
        "4":512,"6":15308,"7":19682}
    powers={}
    for line in data[3:8]:
        prefix,key,size,txt=line.split(" ",3)
        assert prefix=="Powers"
        a={"F4(2)":"F4","E6(2)":"E6","2E6(2).3":"2E6",
           "2F4(2)'":"Tits","3D4(2).3":"3D4"}[key]
        order=adj("2F4",2)//2 if a=="Tits" else adj(a,2)*(3 if a=="3D4" else 1)
        assert order==int(size)
        powers[a]=dict(literal_eval(txt))
        if a in ("2E6","F4"):
            assert powers[a][3]==sorted(set(x for x,_,_ in roots[str(TABLE[a][1])]))
    assert len(powers)==5 and max(powers["3D4"][3])==6
    s,spin=data[-2].rsplit(" ",1)
    assert s.startswith("Spin ")
    g=literal_eval(s[5:])
    assert g==[[0,1],[2,76],[4,798],[6,284],[8,9]]
    assert int(spin)==2*sum(y for x,y in g if x%4==0)-1
    return roots,powers,int(spin)


def at_two(a,roots,powers):
    if a=="Tits":
        ap={p:p**j for p,j in Counter(divide(adj("2F4",2))).items()}
        u=ap.pop(2)//2
    else:
        _,_,sp,_,ap=parts(a,2,1)
        u=sp[2]
        del ap[2]
        if a in ("2E6","F4","E7"):
            assert ap[3]=={"F4":729,"2E6":59049,"E7":177147}[a]
    if a in powers:
        assert sorted(ap)==sorted(powers[a])
    spent=Fraction(0)
    for p,v in ap.items():
        if p==3 and a in ("F4","2E6","E7"):
            for m,t,count in roots[str(TABLE[a][1])]:
                spent+=count**2*2**(m-1)
        else:
            if a in ("F4","Tits","E6"):
                bound=max(powers[a][p])
            else:
                bound={"2E6":20,"E7":36,"E8":64}[a]
                if a=="2E6":
                    assert max(powers[a][p])<=bound
            spent+=Fraction((v-1)**2<<bound,p-1)
    residual=u-6*max(ap.values())-spent
    assert residual>0
    return [a,u,max(ap.values()),str(spent),str(residual)]


def special(a,q):
    s,_,sp,_,ap=parts(a,q,1)
    with Path("simple_cases.tsv").open(encoding="utf-8") as f:
        key={"G2":"G(2, 3)","3D4":"3D(4, 2)"}[a]
        selected=[row for row in DictReader(f,delimiter="\t") if row["group"]==key]
    lost=Fraction(0)
    assert sorted(int(row["prime"]) for row in selected)==sorted(ap)
    for row in selected:
        p=int(row["prime"])
        b=ap[p]//sp[p]
        assert [int(row[k]) for k in ("order","outer_p","P","H","max_minimum")]==[
            s,b,ap[p],s*b,1]
        if p!=q:
            lost+=Fraction(int(row["bad"]),b)
    assert lost.denominator==1
    U=ap[q]*sp[q]
    w=max(ap[p]*sp[p] for p in ap if p!=q)
    j=7 if q==2 else 4
    amount=(j-6)*U if q==2 else 3*U-18*w
    assert amount>lost
    return [a,q,j,U,w,int(lost),amount-int(lost)]


def recompute():
    roots,powers,spin=gap_rows()
    tail=[estimate(a,Q) for a,_,_,Q,_ in DATA]
    low=[local(a,*v,spin) for a in TABLE for v in fields(a)]
    assert len(low)==156 and sum(v[-2]=="first" and Fraction(v[-1])>0 for v in low)==155
    two=[at_two(a,roots,powers) for a in ("Tits","F4","E6","2E6","E7","E8")]
    return dict(low=low,tail=tail,two=two,roots=roots,
                special=[special("3D4",2),special("G2",3)])


def check(cert,reference):
    # Include integer versus boolean / floating / string representation.
    assert json.dumps(cert,sort_keys=True)==json.dumps(reference,sort_keys=True)


def main():
    cert=json.loads(Path("exceptional.json").read_text(encoding="utf-8"))
    ref=recompute()
    check(cert,ref)
    print("Independent exceptional groups",[(k,len(v)) for k,v in ref.items()])
    n=0
    for part in ["low","tail","two","special","4","6","7"]:
        for operation in ("delete","alter","duplicate"):
            bad=deepcopy(cert)
            group=bad[part] if part in bad else bad["roots"][part]
            i=len(group)//2
            if operation=="delete":
                group.pop(i)
            elif operation=="alter":
                v=group[i][-1]
                group[i][-1]=v+1 if type(v)==int else str(Fraction(v)+Fraction(1,10**80))
            else:
                group.insert(i,group[i])
            try:
                check(bad,ref)
            except AssertionError:
                n+=1
            else:
                raise RuntimeError((part,operation))
    print("Independent exceptional checks passed. Rejected",n,"mutations.")


if __name__=="__main__":
    main()
