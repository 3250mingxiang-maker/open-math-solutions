"""Short conflicts using one or two solved variables in the final mixed case."""
from path5_trial import *
from check_connect5 import residual as final_indices
from itertools import permutations

def solve(r,a):
    if r.count(a)+r.count(-a)!=1:return None
    u=r if a in r else inverse(r)
    k=u.index(a)
    return inverse(u[k+1:]+u[:k])
def handle(v,ws,ids,pos,it):
    def test(w):return rejected(w,v.L) or (w and all(abs(i)<=2 for i in w) and amenable(w))
    def save(rules,j,w):
        lits=[ids[i] for i,a in rules]+[ids[j]]
        v.conflicts.append([[[ids[i],a] for i,a in rules],ids[j]])
        print('CONFLICT',it,lits,w,flush=True)
        v.add(*(-x for x in lits))
        return True
    for i,j in permutations(pos,2):
        for a in (4,3):
            s=solve(ws[i],a)
            if s is None:continue
            t=canonical(br.tc.replace(ws[j],a,s))
            if test(t):return save([(i,a)],j,t)
            b=7-a
            p=solve(t,b)
            if p is None:continue
            for h in pos:
                if h==i or h==j:continue
                r=canonical(br.tc.replace(ws[h],a,s))
                w=canonical(br.tc.replace(r,b,p))
                if test(w):return save([(i,a),(j,b)],h,w)
    return False
if __name__=='__main__':
    mf.PENDING=set(final_indices())
    pair=parse(br.table_file(MIX).read_text().splitlines()[64])
    for opt in map(int,sys.argv[1:]):
        u=monotonic()
        v0,steps=prepare(64,opt)
        v0.solver.delete()
        v=Trial().mixed(v0.args,pair,True)
        v.L=pair[0];v.conflicts=[]
        steps[0]='path'
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',64,steps,v.allowed,n,m0,flush=True)
        tri,it=run(v,22500,True,True,lambda w:rejected(w,pair[0]),handle)
        if tri is not None:
            steps.append(v.conflicts)
            Path('.work/pivot5-64.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(64,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
        if tri is not None:break
