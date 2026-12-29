"""Audit every cut certificate, including the branches that need all residues."""
from pathlib import Path
import ctypes as c
import gzip, hashlib
from sweep import sources,np
import networkx as nx
import sys
from collections import Counter
stats=Counter()
rooted='rooted' in sys.argv

dll=c.CDLL(str(Path('rooted.dll' if rooted else 'audit.dll').resolve()))
dll.test.argtypes=[c.c_void_p,c.c_int,c.c_char_p,c.c_int,c.c_int,c.c_void_p]
work=c.create_string_buffer(1000000)

def audit(n,buf):
    stride=2+(n*(n-1)//2+5)//6
    rows,res=divmod(len(buf),stride)
    assert res==0
    out=np.zeros((rows,n),np.int32)
    i=dll.test(work,n,buf,rows,stride,out.ctypes.data)
    assert i==-1,(i,n,buf[i*stride:(i+1)*stride],out[i] if i>=0 else None)
    if rooted and n>=3:
        for row in out[out[:,0]==99]:
            stats[n,int(row[1]),int(row[2])]+=1
    return rows,int((out[:,0]==99).sum())

if __name__=='__main__':
    for n in range(1,8):
        seq=[nx.to_graph6_bytes(g,header=False) for g in nx.graph_atlas_g() if len(g)==n]
        num,rare=audit(n,b''.join(seq))
        print('n',n,'count',num,'full centers',num-rare,'exhaustive residues',rare,flush=True)
    for n,(expected,sha) in sources.items():
        stride=2+(n*(n-1)//2+5)//6
        path=Path(f'graph{n}.g6'+('.gz' if n==10 else ''))
        assert hashlib.sha256(path.read_bytes()).hexdigest()==sha
        num=rare=0
        with (gzip.open if n==10 else open)(path,'rb') as fp:
            while buf:=fp.read(32768*stride):
                rows,count=audit(n,buf)
                num+=rows
                rare+=count
                if num%1048576==0:print('progress',n,num,rare,flush=True)
        assert num==expected
        print('n',n,'count',num,'full centers',num-rare,'exhaustive residues',rare,flush=True)
        if rooted:print('order, max slack set size, sets used',sorted(stats.items()),flush=True)
