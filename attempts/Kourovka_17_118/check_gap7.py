"""Check the representation and counts in (4b) for p=7, m=19.
This tests the proposed necessary quotient, not its existence in any defect.
No third-party dependencies.
"""
from itertools import product,permutations
from math import factorial

p,r,m=7,4,19
all4=tuple(product(range(p),repeat=r))
top=(6,)*r
def comp(e):
    return tuple(a-b for a,b in zip(top,e))

def matrix(perm=tuple(range(r)),i=None,j=None,t=0):
    A=[[int(perm[a]==b) for b in range(r)] for a in range(r)]
    if i is not None:A[i][j]=(A[i][j]+t)%p
    return A

def subst(w,A):
    """Compose a monomial with A in F_7[X_i]/(X_i^7)."""
    v={(0,)*r:1}
    for row,k in zip(A,w):
        for _ in range(k):
            u={}
            for z,c in v.items():
                for j,a in enumerate(row):
                    if a and z[j]<6:
                        s=z[:j]+(z[j]+1,)+z[j+1:]
                        u[s]=(u.get(s,0)+a*c)%p
            v={s:c for s,c in u.items() if c}
    return v

def generators():
    for s in permutations(range(r)):
        yield matrix(s),matrix(tuple(s.index(i) for i in range(r)))
    for i in range(r):
        for t in range(1,p):
            yield matrix(i=i,j=i,t=t-1),matrix(i=i,j=i,t=pow(t,-1,p)-1)
            for j in range(r):
                if i!=j:
                    yield matrix(i=i,j=j,t=t),matrix(i=i,j=j,t=-t)

def main():
    H=[e for e in all4 if sum(e)==m]
    L=[e for e in all4 if sum(e)==5]
    assert len(H)==len(L)==56 and set(L)==set(map(comp,H))
    count=0
    for A,B in generators():
        assert [[sum(A[i][j]*B[j][k] for j in range(r))%p
                 for k in range(r)] for i in range(r)]==matrix()
        left={x:subst(x,A) for x in H}
        right={y:subst(y,B) for y in L}
        for x in H:
            for y in L:
                assert left[x].get(comp(y),0)==right[y].get(comp(x),0)
        count+=1
    for i in range(r):
        assert all(not subst(w,matrix(i=i,j=i,t=-1)) for w in H)
    print('PASS complementary bases',len(H),'and',len(L), 'invertible substitutions',count,
          'coordinate deletions',r)
    # Each linear form to the fifth power has these 56 coefficients.
    piv={}
    for a in all4:
        if not any(a) or next(t for t in a if t)!=1:continue
        row=[]
        for w in L:
            c=factorial(5)
            for i,b in enumerate(w):
                c=c*pow(a[i],b,p)*pow(factorial(b),-1,p)%p
            row.append(c)
        for j in range(len(row)):
            if not row[j]:continue
            if j not in piv:
                piv[j]=[v*pow(row[j],-1,p)%p for v in row]
                break
            row=[(v-row[j]*w)%p for v,w in zip(row,piv[j])]
    assert len(piv)==56
    beta=(5,5,5,4)
    possible=[]
    for b in product(range(26),repeat=4):
        if sum(b)==25 and all(pow(t,i,7)==pow(t,j,7) for i,j in zip(b,beta) for t in range(7)):
            possible.append(b)
    assert set(possible)=={(11,5,5,4),(5,11,5,4),(5,5,11,4),(5,5,5,10)}
    print('PASS fifth power span',len(piv),'balanced weight-25 alternatives',possible)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    main()
