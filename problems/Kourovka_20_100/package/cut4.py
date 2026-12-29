"""Two kinds of integer rows for Section 23, with both blocks retained."""
from collections import defaultdict
from functools import lru_cache
from span_bridge import row, shifts, fmpz_mat, alt

@lru_cache(maxsize=4000)
def F(I,L):
    """Alternating assignment of exponents L to slots with extra powers I."""
    if not I:return {():1}
    q=defaultdict(int)
    a=L[-1]
    for i,h in enumerate(I):
        for w,t in F(I[:i]+I[i+1:],L[:-1]).items():
            if a+h in w: continue
            y=tuple(sorted((a+h,)+w))
            q[y]+=(-1)**(i+y.index(a+h))*t
    return {y:t for y,t in q.items() if t}

def triangle(I,J,z,correction=False):
    """Row with one weight two. The mark is moved ahead of the unmarked list."""
    a=len(I);s=a+1;v=len(J);A=v-2
    # slots U,V,z
    out=defaultdict(int)
    for h in range(s+v):
        typ=1 if h<a else 0 if h<a+v else 2
        power=I[h] if typ==1 else A+J[h-a] if typ==0 else z
        W=I[:h]+I[h+1:] if typ==1 else I
        K=J[:h-a]+J[h-a+1:] if typ==0 else J
        for i in range(len(W)+1 if typ!=2 else 1):
            b=A+typ
            if typ!=2:
                U=tuple(range(typ,typ+i))+tuple(range(typ+i+2,s+1));V=tuple(range(b))+(b+i+1,);Z=typ+i+z
            else:U=tuple(range(2,s+1));V=tuple(range(v));Z=None
            if correction:
                if i!=0 or typ==2:continue
                U=tuple(range(1+typ,s));V=tuple(range(v-1+typ));Z=s+z
            assert len(U)==len(W) and len(K)==len(V)
            for L,t in F(W,U).items():
                if Z in L:continue
                for R,u in F(K,V).items():
                    if Z in R or not set(L).isdisjoint(R):continue
                    e=h+int(typ>0)+sum(x>y for x in L for y in R)
                    T=L+R
                    if Z is not None:e+=sum(x>Z for x in T);T=T+(Z,)
                    out[power,tuple(sorted(T))]+=(-1)**e*t*u
    return {y:t for y,t in out.items() if t}

def matrix(n,D):
    """Use disjoint column blocks even when both refer to the same exponent list."""
    T=(n-1)*(n-2)//2+D-1
    r=[]
    for s in range(n-D+1,D):
        v=n-s;k=T-s*(s-1)-v*(v-1)
        for j in range(k+1):
            for U in shifts(j,s):
                for V in shifts(k-j,v):r.append(((s,U,V),row(U,V),{}))
        if s+1>=D:continue
        for z in range(k+1):
            for j in range(k-z+1):
                for I in shifts(j,s-1):
                    for J in shifts(k-j-z,v):
                        q=triangle(I,J,z)
                        w=triangle(I,J,z,True)
                        assert all(a+sum(L)==T for a,L in list(q)+list(w))
                        r.append(((s,I,J,z),q,w))
    e=(D-1,tuple(range(n-1)))
    keys=sorted(set().union(*(x.keys()|y.keys() for l,x,y in r))|{e})
    M=[[x.get(k,0) for k in keys]+[y.get(k,0) for k in keys] for l,x,y in r]
    g=[int(k==e) for k in keys]+[0]*len(keys)
    return r,keys,M,g

# Integer linear combination producing four times the target.
COMBINATION={
    (3,(0,1,2),(0,1,3,4)):2,
    (3,(0,1,2),(0,1,2,5)):-1,
    (3,(0,1,3),(0,1,2,4)):1,
    (3,(0,1,4),(0,1,2,3)):-1,
    (3,(1,2),(0,1,2,3),0):-1,
    (3,(0,2),(0,1,2,3),1):-1,
    (4,(0,1,2,3),(0,2,3)):-1,
    (4,(0,1,2,3),(0,1,4)):1,
    (4,(0,1,2,4),(0,1,3)):1,
}

def main():
    count=0
    for n in range(6,13):
        for D in range((n+1)//2+2,n):
            rows,K,M,g=matrix(n,D)
            before=fmpz_mat(M).rank(); after=fmpz_mat(M+[g]).rank()
            print('n',n,'D',D,'rows',len(M),'columns per block',len(K),
                'ranks',before,after,flush=True)
            assert before==after
            count+=1
            if (n,D)==(7,6):
                assert (len(M),len(K),before)==(26,16,20)
                assert set(COMBINATION)<=set(l for l,x,y in rows)
                coeff=[COMBINATION.get(l,0) for l,x,y in rows]
                assert [sum(a*b for a,b in zip(c,coeff)) for c in zip(*M)]==[4*x for x in g]
                M0=[m for m,(l,x,y) in zip(M,rows) if len(l)==3]
                assert (fmpz_mat(M0).rank(),fmpz_mat(M0+[g]).rank())==(9,10)
                print('PASS (7,6) old ranks 9 10, nine-row integer certificate for 4 times the target')
        F.cache_clear()
        alt.cache_clear()
    print('PASS expanded span cases',count)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
