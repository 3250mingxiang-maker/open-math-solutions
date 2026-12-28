"""Construct the coset formulas and check their LRAT refutations."""
from orbit7 import *
from check_forks import certify,hashfile
def checkorbit(j,record,unused):
    i,r,c=cases7()[j]
    assert len(record)==4
    n,m,neg,joins=record
    assert not neg
    p=verify_joins(orbit(i,c,r),frozenset([1,2,3]),record)
    return p,(i,r,n,m,len(joins),0)
def ofile(j):
    return Path('.work/orbit7-'+tag7(*cases7()[j])+'.json')
def collectorbit(js):
    d=Path('.work/proof7cosets'+str(js[0]))
    d.mkdir(exist_ok=True)
    for j in js:
        f=ofile(j)
        if not f.exists():
            print('skipping',j,flush=True)
            continue
        log=f.with_suffix('.log')
        if log.exists() and log.read_text().strip().endswith(hashfile(f)):continue
        t=time.monotonic()
        line=certify(j,f.read_bytes(),None,d,checkorbit)
        print(line,round(time.monotonic()-t,2),flush=True)
        log.write_text(line+'\n',encoding='ascii')
if __name__=='__main__':collectorbit(list(map(int,sys.argv[1:])))
