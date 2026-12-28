"""Fresh basepoint on the core tree, and alternative choices for the unmatched variables."""
from round5_trial import *
from time import monotonic
import sys
def parameterize(pair,pos,shift):
    L,D=pair
    a=[(),(1,),(2,)]
    b=[None]*5
    b[pos]=()
    for _ in range(4):
        for e in cells(L):
            for (i,j),(k,l) in permutations(e):
                if b[j] is None:continue
                t=reduced(inverse(a[k])+a[i]+b[j])
                assert b[l] in (None,t)
                b[l]=t
    assert b[:4].count(None)==0
    b[4]=((3,) if shift==4 else b[shift]+(3,))
    c=[]
    for (i,j),(k,l) in cells(D):
        start=() if i==0 else (4,)
        c.extend([start,reduced(inverse(b[l])+b[j]+start)])
    return (a,b,c,None,None)
def prepare(i,opt):
    pair=parse(br.table_file(MIX).read_text().splitlines()[i])
    def cost(t):
        a,b,c=t[:3]
        P={reduced(x+y+z) for x,y,z in product(a,b,c)}
        return (sum(len(w) for w in P),sum(len(w) for u in (a,b,c) for w in u))
    choices=sorted((cost(parameterize(pair,k,h)),k,h) for k in c for h in m if h!=k)
    _,k,h=choices[opt]
    v=Trial().mixed(parameterize(pair,k,h),pair)
    return v,['tree',k,h]
def residual():
    return {int(l.split()[1]) for s in ('fork5','fork5b','fork5c') for l in Path(s+'.log').read_text().splitlines()}
if __name__=='__main__':
    mf.PENDING-=residual()
    print('residual',sorted(mf.PENDING))
    for i in map(int,sys.argv[3:]):
        u=monotonic()
        v,steps=prepare(i,int(sys.argv[2]))
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',i,steps,v.allowed,n,m0,flush=True)
        tri,it=run(v,int(sys.argv[1]),True)
        if tri is not None:
            Path('.work/tree5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
