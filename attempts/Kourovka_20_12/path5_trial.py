"""The last path. Only the marked triangle is active on the first side."""
from tree5_trial import *
from check_connect5 import residual as final_indices

def rejected(w,L):
    if not w or any(abs(x)>2 for x in w):return False
    ports=[]
    for x in w:
        for i in ((x,0) if x>0 else (0,-x)):
            if ports and ports[-1]==i:ports.pop()
            else:ports.append(i)
    # No cyclic pruning needed. Even a closed walk with repeated sites is valid.
    if not ports:return False
    assert len(ports)%2==0
    slots=len(ports)//2
    E=list(map(dict,cells(L)))
    loc={(i,j):s for s,e in enumerate(E) for i,j in e.items()}
    for cut in range(slots):
        states={(i,j) for i in range(slots) for j in range(3) if i!=cut or ports[2*i] not in E[j]}
        while states:
            keep=set()
            for i,j in states:
                for a,b,k in [(ports[2*i],ports[2*i+1],(i+1)%slots),
                              (ports[2*i-1],ports[2*i-2],(i-1)%slots)]:
                    if a in E[j] and (k,loc.get((b,E[j][a]))) not in states:break
                else:keep.add((i,j))
            if states==keep:break
            states=keep
        if not states:return True
    return False

if __name__=='__main__':
    mf.PENDING=set(final_indices())
    i=64
    pair=parse(br.table_file(MIX).read_text().splitlines()[i])
    for opt in map(int,sys.argv[1:]):
        u=monotonic()
        v0,steps=prepare(i,opt)
        v0.solver.delete()
        v=Trial().mixed(v0.args,pair,True)
        steps[0]='path'
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',i,steps,v.allowed,n,m0,flush=True)
        tri,it=run(v,16500,True,True,lambda w:rejected(w,pair[0]))
        if tri is not None:
            Path('.work/path5-64.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
        if tri is not None:break
