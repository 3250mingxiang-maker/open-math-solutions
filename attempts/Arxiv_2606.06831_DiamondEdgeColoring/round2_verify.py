"""Arithmetic part of Sections 5-7. Requires the complete log of round2_finite.cpp."""
from math import comb
from pathlib import Path

def types(d, mu):
    return [t for t in range(1, d//2) if t*(d-2*t)-2 >= (d+1-t)*mu]

def exterior(d):
    # Outside the F-component of the root. Use all edges, even those
    # with no external conflict, to propagate the small side of the cut.
    M=d+1
    best=0
    for t in types(d,0):
        s=M-t
        for i in range(s-1):
            for j in range(2*t+1):
                k=i+j
                loss=(2*i+j+i*max(0,M-k)+(s-i-2)*max(0,k-t)
                      +i*(2*t-j)+(s-i-2)*j)
                if loss>t*(d-2*t)-2:
                    continue
                if 2*k<=d:
                    best=max(best,comb(i,2)+i*j)
                else:
                    assert 2*(k-t)>d
    return best

def critical(d,a):
    M=d+1
    K=comb(M,2)
    Q=d*d//16
    b=a-1
    k=K-b
    assert a>0 and k>0 and 2*b<d
    # A connected complement is excluded by the order under consideration.
    assert 3*(Q+b)<k
    # For q<=0, |T|=M. If L misses at most A edges on M vertices,
    # a large G-clique is forced by the high L-degree vertices.
    A=5*b//2
    assert A<d and 5*b<2*(d-2)
    assert any(A<d-max(2*h,2*A//(h+1)) for h in range(d+1))
    # |T|>M: all support degrees <=d-r, so there is a saturated
    # vertex. The L-neighbors of a witness x are independent in F.
    for q in range(-b,1):
        missing=(5*(q+b))//2
        for r in range(1,d//2):
            slack=-2*q-r*(r+1)
            if slack<0:continue
            assert slack<M+r
            for z in range(1,d+1):
                assert (max(0,d-r-z-missing)+z*max(0,z-2*r-1)>slack), (d,q,r,z)
    # Positive excess. A low-low universal edge requires r<=p.
    for q in range(1,Q+1):
        ell=k-(3*(q+b))//2
        for p in range(1,M):
            t=M-p
            if comb(t,2)<ell:continue
            for r in range(1,d//2):
                if q>r*p:continue
                high=(t*d-2*ell)//r
                assert high>=0
                low=max(0,t-high)
                assert r>p and comb(t,2)-comb(low,2)<ell,(d,q,p,r)
    return k-1

def volume(d,mu,low0,ts,palette):
    # h = z/(10*d). For each outside appearance bound contribution
    # plus h times the gain, then subtract h times the boundary constraint.
    D=d-mu
    assert 2*mu<=d
    candidates=[]
    for z in range(0,141):
        H=10*d
        def row(t):
            # All values scaled by H. Ceil each upper bound.
            best=max(3*H+z*mu,z*(d-t))
            for b in range(low0,D+1):
                best=max(best,(H*d+b-1)//b+z*min(b+mu,d-t))
            return t*(2*best-z*D)-z*(2+mu*(mu+1))
        bound=(d*(d+1)-mu*(D+1))*2*H + D*max(row(t) for t in ts)
        candidates.append(((bound//(2*H)),z))
    top,z=min(candidates)
    assert top<=4*palette,(d,mu,low0,palette,top,z)
    return 4*palette-top,z

def main():
    assert __debug__
    assert all(not types(d,0) for d in (1,2,3))
    raw=Path(__file__).with_name("round2_finite.log").read_text(encoding="utf-8-sig").splitlines()
    assert raw[0]=="d mu T L L0 triples quadruples layer_cases"
    it=iter(raw[1:-1])
    totals=[0]*4
    all_margins=[]
    print("d  max_external  palette  worst_degree_sum_slack  multipliers_z")
    for d in range(4,66):
        a=exterior(d)
        palette=critical(d,a) if a else comb(d+1,2)
        margins=[]
        for mu in range(d+1):
            ts=types(d,mu)
            if not ts:continue
            d0,m0,T,L,low0,tr,quad,layers=map(int,next(it).split())
            assert (d0,m0,T)==(d,mu,max(ts))
            assert 0<L<=low0<=d+2-mu
            assert min(tr,quad,layers)>=0
            totals=[x+y for x,y in zip(totals,[1,tr,quad,layers])]
            margins.append(volume(d,mu,low0,ts,palette))
        print(d,a,palette,min(margins)[0],[z for _,z in margins])
        all_margins.extend(margins)
    assert next(it,None) is None
    assert raw[-1].split()==["PASS",*map(str,totals)]
    print("PASS d=4..65; rows, retained triples, tested four-root cases, layer cases",totals,
          "minimum slack",min(all_margins)[0])

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions are required")
    main()
