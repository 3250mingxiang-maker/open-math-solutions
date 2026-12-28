"""Local components with two or three core copies and one extra column."""
from local5_trial import *
def second(left,e,base=0):
    a,b=groups(left)
    b=[reduced(y+inverse(b[base])) for y in b]
    p=sorted(set(reduced(x+y) for x,y in product(a,b)))
    v=Trial();v.args=[a]
    z=(3,);w=(4,)
    for x,y in combinations(p,2):v.add(-v.eq(x,y))
    if e=='-':
        c=[(),z];d=[w]
    else:
        assert e[1]=='4'
        q=b[int(e[0])]
        c=[(),z,w];d=[q]
    for x,y in combinations(c,2):v.add(-v.eq(x,y))
    if e!='-':
        for t in c[1:]:
            for x in b:v.add(-v.eq(q,x+t))
    t=[reduced(y+h) for y,h in product(b,c)]+d
    W=Counter(reduced(x+y) for x,y in product(a,t))
    for x in W:
        if W[x]==1:v.add(*sorted({v.eq(x,y) for y in W if x!=y}))
    if e!='-':v.add(*(v.gate(*sorted({-v.eq(x+q,r+y) for r,y in product(a,t) if x!=r})) for x in a))
    v.W=sorted(W);v.trans()
    return v
if __name__=='__main__':
    import sys
    pairs=set()
    for i in [9,11,35,63,64,70,72,126]:
        L,Y=br.table_file(MIX).read_text().splitlines()[i].split(' | ')
        pairs.add((L,'-'))
        if Y.count('4')==2:pairs.update((L,e) for e in Y.split())
    for h,(L,e) in enumerate(sorted(pairs,key=lambda p:(p[1]!='-',p))):
        u=monotonic()
        v=second(L.split(),e);n,m0=v.pool.top,len(v.cnf)
        print('CASE',h,L,e,n,m0,flush=True)
        tri,it=run(v,int(sys.argv[1]),True)
        if tri is not None:
            Path('.work/more5-'+str(h)+'.json').write_text(json.dumps([[L,e],n,m0,v.barred,tri],separators=(',',':')))
        print(h,L,e,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)

def repair():
    for h,e in [(0,'-'),(6,'34')]:
        L='01 12 03'
        for k in (1,2,3,0):
            v=second(L.split(),e,k);n,m0=v.pool.top,len(v.cnf)
            tri,it=run(v,4000,True,True)
            if tri is not None:
                Path('.work/more5-'+str(h)+'.json').write_text(json.dumps([[L,e,k],n,m0,v.barred,tri],separators=(',',':')))
                print('DONE',h,k,it)
                break
