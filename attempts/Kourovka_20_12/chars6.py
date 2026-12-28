"""Modular projection check, using only formulas whose profiles come from the full lists."""
from check_six import *
from collections import defaultdict
def profiles(i,limit,opts,p):
    patterns=set()
    # A variable for an identity can be true only when its abelian image vanishes.
    images=defaultdict(list)
    for n,word in p.words.items():
        v=tuple(word.count(F+j)-word.count(F-j) for j in (1,2,3,4,5))
        if not any(v):continue
        if min(v,tuple(-e for e in v))!=v:v=tuple(-e for e in v)
        images[v].append(n)
    keys=list(images)
    for l,t,x,y,d,w,z in opts:
        if l!=i or t<limit:continue
        patterns.add(tuple(k for k,(a,b,c,e,f) in enumerate(keys) if (a*x+b*y+c*d+e*w-f*z)%t==0))
    selection=[[] for _ in keys]
    last=None
    allids=[]
    for pat in sorted(patterns):
        g=p.fresh()
        allids.append(g)
        for k in pat:selection[k].append(g)
        if last is None:last=g
        else:
            p.emit(-g,-last)
            last=p.any([last,g])
    p.emit(*allids)
    for k,row in enumerate(selection):
        for n in images[keys[k]]:p.emit(-n,*row)
    return len(patterns)

def initial(i,steps,limit,opts):
    p,data,nw=structure(i,steps,'twice')
    assert data[1]==[b'',b'g',b'h',b'i'] and data[0][2]==b'j' and data[2][2]==b'a'
    M=profiles(i,limit,opts,p)
    return p,M,nw

def build(i,record,mode):
    assert mode=='prime' and i in DD
    opts=[tuple(map(int,q.split())) for q in Path('characters6.txt').read_text(encoding='ascii').splitlines()]
    steps,n,m,units,joins=record
    assert not units
    p,num,nw=initial(i,steps,19,opts)
    assert num==sum(1 for q in opts if q[0]==i)>0
    return extend(p,i,record,(0,nw),[])

if __name__=='__main__':
    for i in DD:
        d=Path('.work/chrall');d.mkdir(exist_ok=True)
        blob=(d/(str(i)+'.json')).read_bytes()
        s=certify(i,blob,'prime',d,build)
        print(s,flush=True)
        (d/(str(i)+'.log')).write_text(s+'\n')
