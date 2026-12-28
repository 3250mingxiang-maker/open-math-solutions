"""Additional necessary conditions for the last diagonal branch of mark 13."""
from check_six import *
def strengthen(p,data):
    A,B,C=data
    assert catalogue(FOUR)[13]==(('01','02'),('13','23'))
    before=len(p.words)
    for U,V,W,marks in [(A,B,C,('01','02')),([inv(c) for c in C],[inv(b) for b in B],[inv(a) for a in A],('13','23'))]:
        grid=[clean(u+v) for u in U for v in V]
        marked=[]
        for (i,j),(k,l) in tagged(D,marks):
            x=grid[4*i+j]
            assert x==grid[4*k+l] and grid.count(x)==2
            marked.append(x)
        for g in sorted(set(grid)):
            partners=[]
            for z in W:
                collisions=sorted({p.eq(g+z,h+t) for h,t in product(grid,W) if z!=t})
                if g in marked:partners.append(p.yes(-v for v in collisions))
                else:p.emit(*collisions)
            if g in marked:p.twice(partners)
    assert len(p.words)==before

def build(i,record,mode):
    assert i==13 and mode=='diagonal' and len(record)==6
    steps,n,m,units,joins,conflicts=record
    assert not steps and not units
    p,data,nw=structure(i,steps,mode)
    strengthen(p,data)
    p,stats=extend(p,i,record[:5],(0,nw),[])
    for conflict in conflicts:check_elimination(p,data,conflict)
    return p,stats

def read_branch():
    import lzma
    blob=lzma.decompress(Path('open13.xz').read_bytes())
    record=json.loads(blob)
    p,stats=build(13,record,'diagonal')
    print('OPEN 13, reconstructed',stats[4],'group joins and',len(record[-1]),'conflicts,',
          p.count,'variables and',len(p.rows),'clauses',flush=True)
    return p,record

def resume(p,record,limit):
    from pivot6_trial import pivot,make,r,Solver,IDPool
    from pathlib import Path
    steps,n,m,units,prefix,conflicts=record
    base,(A,B,C),_=structure(13,steps,'diagonal')
    v,_=make(13,'diagonal')
    v.solver.delete()
    v.sets=[A+B,B+C]
    v.ind=13
    v.basecount=len(base.words)
    v.conflicts=conflicts
    v.cnf=p.rows
    v.pool=IDPool(start_from=p.count+1)
    v.solver=Solver(name='cadical195',bootstrap_with=p.rows)
    v.rel={tuple(x-F for x in w):num for w,num in p.id.items()}
    def more(v,ws,ids,pos,it):
        return pivot(v,ws,ids,[j for j in pos if j<v.basecount],it)
    extra,it=r.run(v,limit,True,fallback=more)
    if extra is None:
        print('OPEN after',it,'additional rounds. No exclusion.')
        return
    d=Path('.work/restart13')
    d.mkdir(parents=True,exist_ok=True)
    b=json.dumps([steps,n,m,units,prefix+extra,v.conflicts],separators=(',',':')).encode('ascii')
    (d/'candidate.json').write_bytes(b)
    line=certify(13,b,'diagonal',d,build)
    (d/'checked.log').write_text(line+'\n',encoding='ascii')
    print(line)

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description='An incomplete diagonal branch. No exclusion is assumed.')
    ap.add_argument('--resume',type=int,help='try this many additional search iterations')
    args=ap.parse_args()
    p,record=read_branch()
    if args.resume is not None:
        assert args.resume>=0
        resume(p,record,args.resume)
