"""Try a small integer correction of the active prices at a prescribed floor.
Exploratory. A candidate is never accepted without the full discharging replay.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import subprocess,json,sys,warnings
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import milp,Bounds,LinearConstraint

def solve(name,tag,radius,goal):
    base=json.loads(Path(name).read_text())
    D={tuple(r[:4]):r[4] for r in base['prices']}
    t=base['reserve'];assert goal<=6*t and goal-base['floor6']<=6*radius
    active=tag+'active.txt'
    Path(active).write_text(''.join(f'{w} {c}\n'for w,c in base['extra']))
    oracle=subprocess.Popen([str(Path('flank6.exe').resolve()),active,str(t)],
                            stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    try:
        n,nr=map(int,oracle.stdout.readline().split())
        K=np.fromfile('key6.bin',np.uint64).reshape(-1,4)
        assert n==len(K)
        p=[0]+[D.get(tuple(k),0)for k in K.tolist()]
        high=goal+6*radius+1
        print(high,nr,file=oracle.stdin)
        print(*p[1:],file=oracle.stdin,flush=True)
        R={}
        for s in oracle.stdout:
            if s.startswith('end '):break
            c,w,*keys=map(int,s.split())
            slack=c+sum(p[x]if x>=0 else -p[-x]for x in keys)-goal
            d=Counter()
            for x in keys:
                if x:d[abs(x)]+=1 if x>0 else -1
            row=tuple(sorted((x,y)for x,y in d.items()if y))
            R[row]=min(R.get(row,10**18),slack)
        else:raise ValueError('oracle interrupted')
        print(s.strip(),'unique',len(R),'min',min(R.values()),flush=True)
    finally:
        oracle.stdin.close();assert oracle.wait()==0
    assert min(R.values())>=base['floor6']-goal
    cols={k:i for i,k in enumerate(sorted({k for row in R for k,v in row}))}
    A=[];J=[];V=[];rhs=[]
    for i,(row,z)in enumerate(R.items()):
        for k,v in row:A.append(i);J.append(cols[k]);V.append(-v)
        rhs.append(z)
    M=coo_matrix((V,(A,J)),shape=(len(R),len(cols))).tocsc()
    m=len(cols)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        res=milp(np.zeros(m),integrality=np.ones(m),bounds=Bounds(-radius,radius),
                 constraints=LinearConstraint(M,ub=rhs),
                 options={'threads':1,'parallel':False,'time_limit':100.})
    print(res.message,flush=True)
    if res.x is None:return
    z=[round(float(v))for v in res.x]
    assert all(abs(v)<=radius for v in z)
    assert all(slack+sum(z[cols[k]]*v for k,v in row)>=0 for row,slack in R.items())
    for k,i in cols.items():p[k]+=z[i]
    base['prices']=[[*K[i-1].tolist(),v]for i,v in enumerate(p)if v]
    base['floor6']=goal
    base['bound']=str(Fraction(18,43)+(1381796+Fraction(goal,6))/917809200)
    Path(tag+'best.json').write_text(json.dumps(base,separators=(',',':')))
    print('candidate',tag+'best.json','changes',sum(x!=0 for x in z))
if __name__=='__main__':solve(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
