"""A local characterization of the entire Salo-Torma switch family.
There are no input prices or LPs. No hitting rows are used for the converse.
All coordinates and overlaps are physical. Requires ordinary Python only.
"""
from collections import defaultdict, Counter
from brick import moves,rotate
if not __debug__:raise SystemExit('assertions must be enabled')
MASK=26973497722367974736872614604099959047
F=[(0,0),(1,0),(2,0),(2,1),(1,1),(0,1)]
dirs=[(0,0)]+moves[2:]+moves[:2]
def translate(S,d):return [(x+d[0],y+d[1]) for x,y in S]
def grow(S):return sorted(set().union(*(translate(S,d) for d in dirs)))
Q=grow(F);G=grow(Q);H=grow(G)
def iso(p,i):
    if i>=6:p=2-p[0],p[1]
    for j in range(i%6):p=rotate(p)
    return p
def delta(i,d):
    a,b=iso((0,0),i);x,y=iso(d,i)
    assert not (x+y-a-b)%2
    return (-3*(x-a)-2*(y-b))%63
def options(S,i,m):
    root=0;flips={}
    for j,v in enumerate(S):
        x,y=iso(v,i)
        k=(-6*x-4*y+(x+y)%2+2*m)%126
        root|=((MASK>>k)&1)<<j
        if k in (102,107):
            a=(x,y+int(k==107))
            flips[a]=flips.get(a,0)|(1<<j)
    V={root}
    for f in flips.values():V|={w^f for w in V}
    assert len(V)==2**len(flips)
    return V
def book(S):
    D=defaultdict(list)
    for i in range(12):
        for m in range(63):
            for w in options(S,i,m):D[w].append((i,m))
    return dict(D)
def remap(A,B):
    # Use fixed eight-bit blocks, explicitly preserving site order.
    tables=[]
    for i in range(0,len(A),8):
        tab=[0]
        for p in A[i:i+8]:
            z=1<<B.index(p) if p in B else 0
            tab+=[x|z for x in tab]
        tables.append(tab)
    def convert(w):
        z=0
        for tab in tables:z|=tab[w&255];w>>=8
        assert w==0
        return z
    return convert
def join(S,lists):
    known=0;choices={0}
    for A,W in lists:
        assert set(A)<=set(S)
        f=remap(A,S);on=f((1<<len(A))-1)
        assert on.bit_count()==len(A)
        groups=defaultdict(list)
        for w in W:
            t=f(w);groups[t&known].append(t)
        choices={v|t for v in choices for t in groups.get(v&on,())}
        known|=on
    assert known==(1<<len(S))-1
    return choices
def prune(A,W,expected):
    R=grow(A);central=remap(R,A)
    goal=set(book(A))
    counts=[]
    for j in range(len(expected)):
        assert goal<=W
        B=join(R,[(translate(A,d),W)for d in dirs])
        V={central(w) for w in B}
        assert goal<=V<=W
        counts.append((len(W),len(B),len(V)))
        if V==W:break
        W=V
    assert counts==expected and W==V
    print('area',len(A),'(input, extensions, retained)',counts)
    return B
def run():
    assert (len(Q),len(G),len(H))==(24,54,96)
    assert MASK.bit_count()==53 and (MASK>>102)&1==0 and (MASK>>107)&1==1
    patches=[sorted(set(Q)&set(translate(Q,d)))for d in moves]
    assert all(len(S)==16 for S in patches)
    lists=[(S,book(S))for S in patches]
    assert all(len(W)==231 for S,W in lists)
    A=join(Q,lists)
    print('six 16-site dictionaries of 231 patterns, input Q-words',len(A))
    B=prune(Q,A,[(388,2584,376),(376,2254,370),(370,2242,370)])
    D=prune(G,B,[(2242,5092,1120),(1120,2080,808),(808,1480,694),(694,1096,658),
                 (658,988,634),(634,928,598),(598,888,594),(594,888,594)])
    prune(H,D,[(888,1224,804),(804,1092,804)])
    true=book(H);assert len(true)==804
    frames=(0,1,2,6,7,8)
    state={}
    for w,tags in true.items():
        (i,m),(j,n)=tags
        assert i in frames and j==i+3 and (m+n)%63==49
        state[w]=i,m
    assert len(set(state.values()))==378
    # The reference anchor and switched site can both be seen on a
    # translated H. Check this in every rotated or reflected frame.
    for i in frames:
        image={iso(p,i)for p in H}
        assert {(0,0),(0,-1)}<=image
        assert sorted(delta(i,d) for d in moves)==[1,5,6,57,58,62]
    for d in moves:
        T=translate(H,d)
        I=sorted(set(H)&set(T))
        assert len(I)==80
        left,right=remap(H,I),remap(T,I)
        neighbors=defaultdict(list)
        for v in true:neighbors[right(v)].append(v)
        count=0
        for w,(i,m) in state.items():
            assert left(w) in neighbors
            for v in neighbors[left(w)]:
                assert state[v]==(i,(m+delta(i,d))%63)
                count+=1
        assert len(neighbors)==724 and count==888
        print('step',d,'matching pairs',count,'overlap keys',len(neighbors))
    print('PASS 804 local words, 378 orientation/phase labels, 5328 directed matches')
if __name__=='__main__':run()
