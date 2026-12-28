from round5_trial import *
from time import monotonic
def main(i):
    pair=parse(br.table_file(FOUR).read_text().splitlines()[i])
    inp,steps=br.tc.simplify(FOUR,pair)
    a,b,c=inp[:3]
    assert len(pair[1])==3 and not br.tc.double_parallel(FOUR,pair)
    v=Trial();v.start(FOUR,inp,pair)
    O=[set(),set()]
    for h,x in enumerate(a):
        for y in b:
            for j,z in enumerate(c):
                O[(h>=2)^(j==3)].add(reduced(x+y+z))
    for h in sorted(O[0]):
        for k in sorted(O[1]):v.add(-v.eq(h,k))
    v.trans()
    v.args=[[]]
    return v,steps
if __name__=='__main__':
    import sys
    for i in map(int,sys.argv[2:]):
        u=monotonic()
        v,steps=main(i)
        n,m0=v.pool.top,len(v.cnf)
        print('CASE',i,n,m0,len(v.rel),flush=True)
        tri,it=run(v,int(sys.argv[1]),True)
        if tri is not None:
            assert not v.barred
            Path('.work/diag5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-u,3),flush=True)
