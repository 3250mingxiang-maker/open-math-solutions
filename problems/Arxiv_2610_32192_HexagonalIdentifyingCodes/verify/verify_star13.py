"""Integer verification of the sharp bound when all vertex stars are in the
reference language. Requires no optimization libraries or external data."""
from pathlib import Path
from verify_rigidity import *
from brick import nb
import json,hashlib

def vertex_star(p):
    # The three faces incident at p, built by direct translation.
    S=[translate(F,(p[0]-x,p[1]-y)) for x,y in F if (p[0]-x+p[1]-y)%2==0]
    assert len(S)==3 and all(p in s for s in S)
    V=sorted(set().union(*S))
    assert len(V)==13 and set().union(*(nb(u)for u in nb(p)))<=set(V)
    return V

def enumerate_words():
    V=[vertex_star(p) for p in F]
    assert all(set(S)<=set(Q) for S in V)
    words=[(S,book(S))for S in V]
    assert all(len(B)==174 for _,B in words)
    A=join(Q,words)
    assert len(A)==722
    for S,expected in [(Q,[(14464,698),(13768,698)]),
                       (G,[(171322,8226),(81418,6128),(57076,5228),(41440,5000),
                           (39028,4952),(38428,4940),(38260,4940)])]:
        R=grow(S);center=remap(R,S)
        for n,m in expected:
            extended=join(R,[(translate(S,d),A)for d in dirs])
            retained={center(w)for w in extended}
            print('sites',len(S),'in',len(A),'extensions',len(extended),'retained',len(retained))
            assert (len(extended),len(retained))==(n,m)
            assert retained<=A
            A=retained
        A=extended
    assert R==H
    return A

def check_prices(A):
    data=Path('star_certificate.json').read_bytes()
    print('SHA256',hashlib.sha256(data).hexdigest())
    obj=json.loads(data);scale=obj['scale'];P={}
    assert type(scale)==int and scale>0 and obj['margin']==scale
    E=sorted(set(H)&set(translate(H,(2,0))))
    assert len(E)==80
    for k,v in obj['prices']:
        assert type(k)==type(v)==int and 0<=k<1<<80 and v
        for sx in [False,True]:
            for sy in [False,True]:
                # Independent transport of the selected sites in a price key.
                t=sum(1<<E.index((4-x if sx else x,1-y if sy else y))
                      for j,(x,y)in enumerate(E) if k>>j&1)
                y=-v if sx else v
                assert P.setdefault(t,y)==y
    face=remap(H,F);true=set(book(H));assert true<=A
    # Transport the sites, then restrict directly to the east overlap.
    projs=[remap([iso(p,i)for p in H],E) for i in range(6)]
    exact=tight=0
    for w in A:
        z=scale*(21*face(w).bit_count()-53)+sum(P.get(f(w),0)for f in projs)
        if w in true:
            assert z==0
            exact+=1
        else:
            assert z>=scale
            tight+=z==scale
    print('PASS',len(A),'words',len(obj['prices']),'prices',len(P),'expanded',exact,'zero',tight,'at margin one')
    return true

def sharpness(true):
    # Axial coordinates (x,y,s) and index 2(x-3y)+s modulo 28.
    M=38352171
    assert 0<M<1<<28 and M.bit_count()==12
    def bit(p):
        i,j=p;s=(i+j)%2
        x=(j-i-s)//2;y=(j+i-s)//2
        assert (y-x,x+y+s)==p
        return M>>(2*(x-3*y)+s)%28&1
    def word(S):return sum(bit(p)<<i for i,p in enumerate(S))
    def trace(u):return {p for p in nb(u)if bit(p)}
    count=0
    for m in range(14):
        assert word(translate(H,(-m,m))) not in true
        for s in (0,1):
            p=(-m,m+s)
            count+=bit(p)
            B=vertex_star((0,s))
            assert word(translate(B,(-m,m))) in book(B)
            tr=trace(p)
            assert tr
            U=set().union(*(nb(x)for x in nb(p)))-{p}
            assert len(U)==9 and all(trace(q)!=tr for q in U)
    assert count==12 and 126*count-53*28==28
    print('SHARP 12/28, all 28 stars allowed, 14 of 14 H words outside the reference family')
if __name__=='__main__':sharpness(check_prices(enumerate_words()))
