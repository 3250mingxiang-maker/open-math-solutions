"""Independent permutation checks for the support bound in third.md."""
from class_math import parts
from involution_tiles import cycles, permutation, standard
from explore import invert, conjugate
from random import Random
from bounded_support import missing

def mul(x,y):
    return [x[i] for i in y]

def swap(n,a,b):
    s=list(range(n))
    s[a],s[b]=b,a
    return s

def type_of(x):
    assert sorted(x)==list(range(len(x)))
    return sorted(map(len,cycles(x)),reverse=True)

def local_tests():
    x=permutation(standard([3,3,3]))
    c=permutation([[5,8,4,2],[3,0,6,7],[1]])
    assert mul(x,c)==permutation([[0,7,4],[1,2,3],[5,6,8]])
    for sizes,ct,yt,v in [
        ([3,1],[[0,2,1,3]],[[1,3],[0],[2]],0),
        ([3,2],[[0,1,3,4],[2]],[[0,2],[1,4],[3]],3)]:
        x=permutation(standard(sizes))
        c=permutation(ct)
        y=permutation(yt)
        assert mul(x,c)==y and y[v]==v
        assert any(len(a)==2 and invert(c)[v] in a for a in cycles(y))

def glue(L,t,rng):
    # The first two demands will each be shortened by p, then enlarged
    # one letter at a time. An odd local sign uses a distinguished point.
    A=sum(t)
    p=(A-L+1)//2
    r=list(t)
    r[0]-=p; r[1]-=p
    s=L-sum(r)
    assert s in (0,1) and min(r)>=1 and p>=1
    odd=(A-len(t))%2
    soft=next(i for i,a in enumerate(r) if a%2==0) if odd else None
    if odd: r[soft]-=1
    groups=standard(r+[1]*s)
    c=permutation(groups)
    N=L-odd
    i=1 if soft==1 else 0
    j=1-i
    z=groups[i][0]
    a=groups[j][0]
    # Force the directed edge a -> z in a long y. Search for long x=y c^-1.
    other=[h for h in range(N) if h not in (a,z)]
    for _ in range(2000):
        rng.shuffle(other)
        y=permutation([[a,z]+other])
        x=mul(y,invert(c))
        if type_of(x)==[N]: break
    else: raise RuntimeError(('no long pair found',L,t,r))
    if odd:
        v=N
        w=groups[soft][0]
        x=mul(x+[v],swap(L,v,w))
        c=mul(swap(L,v,w),c+[v])
        y.append(v)
    for stage in range(p+1):
        assert mul(x,c)==y
        assert type_of(x)==[L]+[2]*stage
        assert type_of(y)==[L-odd]+[2]*stage+[1]*odd
        want=[t[0]-p+stage,t[1]-p+stage,*t[2:]]+[1]*s
        assert type_of(c)==sorted(want,reverse=True)
        if odd:
            assert y[v]==v and c[v]!=v
            assert any(len(h)==N and invert(c)[v] in h for h in cycles(y))
        if stage==p: break
        u=len(c)
        a=invert(y)[z]
        assert not odd or invert(c)[v]!=a
        x.extend([u+1,u])
        y=list(conjugate(y+[u+1,u],swap(u+2,z,u)))
        c=mul(mul(c+[u,u+1],swap(u+2,a,u+1)),swap(u+2,z,u))
    return odd

def bound_tests(n):
    targets=[u for m in range(3,n+1) for u in parts(m) if 1 not in u and (m-len(u))%2==0]
    if not targets: return 0
    count=0
    second=None
    for i,(t,bits) in enumerate(zip(parts(n),missing(n,targets))):
        b,f=t.count(2),t.count(1)
        T=n-f-2*b
        if not f+b: continue
        B=b-int(f==0)
        for j,u in enumerate(targets):
            m=sum(u)
            if T>=m and T+2*B>=2*m-1:
                if (bits>>j)&1:
                    if second is None:
                        assert all(65521%r!=0 for r in range(2,257))
                        second=missing(n,targets,65521)
                    assert not (second[i]>>j)&1,(n,t,u)
                count+=1
    return count

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    local_tests()
    rng=Random(1912)
    checked=[0,0]
    for L in range(3,21):
        # Generate precisely the first prefixes over capacity, disallowing
        # exact fills and a first demand greater than L.
        for k in range(2,L+1):
            for S in range(max(k,L-k+1),L):
                for prefix in parts(S):
                    if prefix[-1]<k: continue
                    checked[glue(L,prefix+(k,),rng)]+=1
    print("Verified local products and over-capacity groups (even, odd):",*checked,flush=True)
    print("Verified sufficient loop criterion up to 22 letters:",sum(bound_tests(n) for n in range(3,23)))
