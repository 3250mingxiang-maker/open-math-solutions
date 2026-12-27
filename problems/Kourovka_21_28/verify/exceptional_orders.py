"""Order and subfield bounds. All integer and rational calculations are exact."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
from weyl import *
from sympy import primerange

def l2(k):
    for p in primerange(2,k+1):
        r=p
        for f in range(1,13):
            if r>k:break
            if r>=4:yield (r,f*r*(r*r-1))
            r*=p

def fixed_rows():
    certificates={}
    U=6*8**3*63*513
    L=lambda d,q,s:q**(d*(d-1)//2)*prod(q**j-s**j for j in range(2,d+1))
    Sz=lambda q:q*q*(q*q+1)*(q-1)
    labels={
        'G2':(7,256,[8,13],[12096,1344]),
        'F4':(3,300,[8,13,17,25,27],[3*211341312,27*5616]),
        'E6':(2,64,[8,11,13,19],[95040,50232960,35942400,729*5616]),
        '2E6':(2,64,[8,11,13,19],[35942400,729*5616]),
        'E7':(2,128,range(4,38),[95040,44352000,145926144000,12096,U,887040]),
        'E8':(2,256,range(4,2625),[1440,5040,7920,2*50232960,90745943887872000,
            2*L(3,3,1),4*L(3,4,1),2*L(3,3,-1),4*L(3,4,-1),U,51840,3*Sz(8),
            2*L(3,5,1),2*L(4,5,1),5**4*24*624,5*Sz(32),3*211341312,35942400,
            125*L(3,5,1),2**15*L(5,2,1),60*720*2,
            # Broader non-defining characteristic list in Litterick, Table 1.0.
            factorial(18),190080,175560,1209600,1451520,6*174182400,2*4245696,2*L(4,3,1)])
    }
    for g,(a,b,relevant,M) in labels.items():
        n=int(g[-1])
        M=M+[m for r,m in l2(max(relevant)) if r in relevant]
        c={'E6':3,'2E6':3,'E7':2}.get(g,1)
        mass=sum(w for w,_ in cyclic(g))
        tail=mass*(1-F(c*max(M),(b-1)**n))
        assert tail>T,(g,mass,tail)
        minimum=(F(1),0,0);count=0
        for q in range(a,b):
            if not is_prime_power(q):continue
            z=gcd(c,q+1 if g=='2E6' else q-1)
            # A common denominator and precomputed weights for one-order tests.
            tori=structure(g,q)
            den=lcm(*(w.denominator*prod(cyc) for w,cyc in tori))
            terms=[(int(w*den/prod(cyc)),cyc) for w,cyc in tori]
            assert sum(u*prod(cyc) for u,cyc in terms)==den
            exp=lcm(*(cyc[-1] for _,cyc in tori if cyc))
            effective={gcd(exp,z*m) for m in M}
            count+=len(effective)
            for m in effective:
                v=1-F(sum(u*prod(gcd(c,m) for c in cyc) for u,cyc in terms),den)
                assert v>T,(g,q,m,v)
                minimum=min(minimum,(v,q,m))
        assert minimum[0]==exc(g,minimum[1],[minimum[2]])
        certificates[g]=(tuple(M),min(tail,minimum[0]))
        print('fixed',g,len(M),'orders',count,'effective, cyclic mass',mass,'tail',tail,'min',minimum,flush=True)

    return certificates

def subfields():
    certificates={}
    for g in ['G2','3D4','F4','E6','2E6','E7','E8']:
        n=int(g[-1])
        c={'E6':9,'2E6':9,'E7':4}.get(g,1)
        mass=sum(w for w,_ in cyclic(g))
        tail=mass*(1-F(c*len(weyl(g)),7**n))
        assert tail>T,(g,mass,tail)
        rows=[]
        for r in range(2,8):
            if not is_prime_power(r):continue
            for b in [2,3,5]:
                q=r**b
                if q>=64 or (g=='2E6' and b==2):continue
                for h in ([g,'2E6'] if g=='E6' and b==2 else [g]):
                    ms=[c*prod(cyclo(r,e) for e in set(ds)) for _,ds,_ in weyl(h)]
                    v=exc(g,q,ms)
                    assert v>T,(g,q,h,r,v)
                    rows.append((v,q,h,r))
        certificates[g]=(c,rows,tail)
        print('subfields',g,len(rows),'cyclic mass',mass,'tail',tail,'min',min(rows),flush=True)

    return certificates

if __name__=='__main__':
    assert __debug__
    subfields()
    fixed_rows()
