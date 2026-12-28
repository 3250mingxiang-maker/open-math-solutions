"""Parallel first matching, both opposite pairs intersect it in one letter.
The finite checks for the path argument in section 194 are independent of SAT.
"""
if not __debug__:raise RuntimeError('assertions required')
from itertools import combinations,product
from collections import Counter
from prior_audit import F,inv,clean,relator,pivot
from table_checks import catalogue

def grid():
    one,x,y,d=b'',b'g',b'h',b'i'
    E=(one,inv(x));B=(one,x,y,d);C=(one,inv(y))
    M=Counter(clean(a+b+c) for a,b,c in product(E,B,C))
    assert len(M)==12
    assert M[one]==3 and M[inv(y)]==M[inv(x)]==2
    assert sorted(M.values())==[1]*9+[2,2,3]
    assert all(M[t]==1 for t in (x,y,d,inv(x)+d,inv(x)+inv(y)))
    hs=Counter(relator(inv(a)+b) for a,b in combinations(M,2))
    extra=[(a,b) for a,b in combinations(M,2) if not pivot(relator(inv(a)+b))]
    assert len(extra)==1 and set(extra[0])=={x+inv(y),inv(x)+y}
    assert len(hs)==26 and sum(hs.values())==66
    out=[]
    for w in sorted(hs):
        if not pivot(w):continue
        a,z=pivot(w)
        image=[clean(b.replace(a,z).replace(inv(a),inv(z))) for b in B]
        if len(set(image))<4:continue
        assert len({abs(t-F) for b in image for t in b})==2
        out.append(w)
    assert len(out)==19
    return out

def direct(i):
    assert i in range(4)
    X,Y=catalogue((4,4,4))[i]
    assert X==('01','01') and Y[0]=='02' and Y[1] in ('02','03','12','13')
    B=(b'',b'g',b'h',b'i')
    E=(b'',inv(B[1]))
    P=sorted({clean(a+b) for a,b in product(E,B)})
    S=[]
    for j,k in Y:
        assert int(j)<2<=int(k)
        f=clean(inv(B[int(k)])+B[int(j)])
        S.append(sorted({clean(p+c) for p,c in product(P,[b'',f])}))
    assert len(P)==7 and list(map(len,S))==[12,12]
    # Solve p=w*q, or s=t*z, retaining all possibilities even if degenerate.
    w={clean(p+inv(q)) for p,q in product(P,P)}
    z={clean(inv(t)+s) for s,t in product(*S)}
    # A or C would have repetitions or commute if the following free
    # equalities already hold. No converse to this screening is needed.
    def passes(L):
        return len(set(L))==4 and any(clean(a+b)!=clean(b+a) for a,b in combinations(L,2))
    w={t for t in w if passes([*E,t,clean(t+E[1])])}
    j,k=Y[1]
    f=clean(inv(B[int(k)])+B[int(j)])
    z={t for t in z if passes([b'',inv(B[2]),t,clean(f+t)])}
    return sorted(w),sorted(z)

def audit():
    words=grid()
    print('PASS 12 local labels, 66 comparisons, 26 identity words, one exceptional pair,',len(words),'nondegenerate one-letter eliminations')
    summary=[(i,*map(len,direct(i))) for i in range(4)]
    assert summary==[(0,32,82),(1,32,83),(2,32,83),(3,32,83)]
    print('PASS parallel cases (index, row-shift words, column-shift words)',summary)
if __name__=='__main__':audit()
