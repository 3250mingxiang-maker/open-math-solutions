from round5_trial import *
from time import monotonic
def groups(left):
    A=[(),(1,),(2,)];B=[(),None,None,None]
    for _ in range(4):
        for s,rows in zip(left,((0,1),(0,2),(1,2))):
            for (i,j),(k,l) in permutations(zip(rows,map(int,s))):
                if B[j] is None:continue
                h=reduced(inverse(A[k])+A[i]+B[j])
                assert B[l] in (None,h)
                B[l]=h
    assert None not in B
    return A,B
def problem(left,e):
    a,b=groups(left)
    p=sorted(set(reduced(x+y) for x,y in product(a,b)))
    assert len(p)==9
    i,j=map(int,e)
    v=Trial();v.args=[a]
    z=(3,);w=(4,);q=b[i]
    for x,y in combinations(p,2):v.add(-v.eq(x,y))
    if j==4:
        c=[(),z];d=[q,w]
    else:
        c=[(),reduced(inverse(b[j])+q),z];d=[w]
    for x,y in combinations(c,2):v.add(-v.eq(x,y))
    v.add(-v.eq(q,w))
    for x in b:v.add(-v.eq(q,x+z))
    t=[reduced(y+h) for y,h in product(b,c)]+d
    assert t.count(q)==2
    W=Counter(reduced(x+y) for x,y in product(a,t))
    for x in W:
        if W[x]==1:v.add(*sorted({v.eq(x,y) for y in W if x!=y}))
    v.add(*(v.gate(*sorted({-v.eq(x+q,r+y) for r,y in product(a,t) if x!=r})) for x in a))
    v.W=sorted(W);v.trans()
    return v
if __name__=='__main__':
    import sys
    cases={9,10,11,35,57,61,63,64,65,70,72,123,126}
    pairs={}
    for i in sorted(cases):
        (left,right)=br.table_file(MIX).read_text().splitlines()[i].split(' | ')
        for e in right.split():
            if right.count('4')==1 and e[1]=='4':continue
            pairs.setdefault((left,e),[]).append(i)
    for h,(L,e) in enumerate(pairs):
        u=monotonic()
        v=problem(L.split(),e);n,m0=v.pool.top,len(v.cnf)
        tri,it=run(v,int(sys.argv[1]),True)
        if tri is not None:
            Path('.work/local5-'+str(h)+'.json').write_text(json.dumps([[L,e],n,m0,v.barred,tri],separators=(',',':')))
        print(h,L,e,pairs[L,e],('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
