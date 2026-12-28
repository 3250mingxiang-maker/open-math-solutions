"""Build an exact discharging table for codes using only reference vertex stars."""
from verify_rigidity import *
from pathlib import Path
from fractions import Fraction
import sys,json
def around(p):
    return sorted(set().union(*(translate(F,(p[0]-x,p[1]-y)) for x,y in F if (p[0]-x+p[1]-y)%2==0)))
def restricted():
    Z=[around(p) for p in F]
    sets=[(S,book(S)) for S in Z]
    assert all(len(S)==13 and len(W)==174 for S,W in sets)
    A=join(Q,sets)
    assert len(A)==722
    for S,steps in [(Q,2),(G,7)]:
        T=grow(S);f=remap(T,S)
        for j in range(steps):
            B=join(T,[(translate(S,d),A) for d in dirs])
            V={f(w)for w in B}
            print('stars',len(S),'input',len(A),'extensions',len(B),'survivors',len(V),flush=True)
            assert V<=A
            A=V
        A=B
    assert len(A)==38260
    return A
def acts(S):
    return [remap([iso(p,i) for p in S],S)for i in range(12)]
def construct(A,compact):
    X=sorted(set(H)&set(translate(H,(2,0))))
    assert len(X)==80
    h=remap([(4-x,y)for x,y in X],X)
    v=remap([(x,1-y)for x,y in X],X)
    east=remap(H,X)
    center=remap(H,F)
    R=acts(H)
    true=set(book(H));assert true<=A
    words=sorted(w for w in A if not compact or w==min(r(w)for r in R))
    coeff=[];rhs=[];bad=[]
    for w in words:
        d=Counter()
        for r in R[:6]:
            k=east(r(w));a=min(k,v(k));b=min(h(k),h(v(k)))
            if a!=b:d[min(a,b)]+=1 if a<b else -1
        coeff.append({k:z for k,z in d.items() if z});rhs.append(21*center(w).bit_count()-53);bad.append(int(w not in true))
    return words,coeff,rhs,bad
def solve(A):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    import warnings
    W,C,B,D=construct(A,True)
    idx={k:i for i,k in enumerate(sorted(set().union(*(set(c)for c in C))))}
    R=[];K=[];V=[]
    for j,c in enumerate(C):
        for k,v in c.items():R.append(j);K.append(idx[k]);V.append(-v)
        R.append(j);K.append(len(idx));V.append(D[j])
    M=coo_matrix((V,(R,K)),shape=(len(B),len(idx)+1)).tocsr()
    print('rows',len(W),'variables',len(idx),'true',D.count(0),flush=True)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        r=linprog([0.]*len(idx)+[-1.],A_ub=M,b_ub=B,bounds=[(-250,250)]*len(idx)+[(-100.,5.)],method='highs-ds',options={'threads':1,'parallel':False,'time_limit':120})
    print(r.message,'margin',-r.fun,flush=True)
    if -r.fun<1.e-7:
        I=[(W[i],float(-x))for i,x in enumerate(r.ineqlin.marginals)if x<-1.e-8]
        print('support',len(I),'outside',sum(v for w,v in I if w not in book(H)))
        Path('star_dual.json').write_text(json.dumps(I));return
    # Round the solvent part, then solve a small exact linear system on
    # the switch-family words to remove any rounding error there.
    import sympy as sym
    E=[i for i in range(len(B)) if not D[i]]
    variables=sorted(set().union(*(set(C[i])for i in E)))
    scale=10**10
    P={k:round(float(r.x[i])*scale)for k,i in idx.items()}
    residual=[-scale*B[i]-sum(P[k]*a for k,a in C[i].items())for i in E]
    mat=sym.Matrix([[C[i].get(k,0)for k in variables]+[s] for i,s in zip(E,residual)])
    M,piv=mat.rref()
    assert len(variables) not in piv
    for j,k in enumerate(piv):P[variables[k]]+=Fraction(M[j,-1])
    from math import lcm
    den=lcm(*(v.denominator for v in P.values()))
    P={k:int(v*den)for k,v in P.items()if v}
    scale*=den
    Z=[scale*b+sum(P.get(k,0)*v for k,v in c.items())for c,b in zip(C,B)]
    assert all((z>0 if d else z==0) for z,d in zip(Z,D))
    margin=min(z for z in Z if z>0)
    print('scale',scale,'prices',len(P),'min extra',margin,flush=True)
    Path('star_certificate.json').write_text(json.dumps({'scale':scale,'margin':margin,'prices':sorted(P.items())},separators=(',',':'))+'\n')
if __name__=='__main__':solve(restricted())
