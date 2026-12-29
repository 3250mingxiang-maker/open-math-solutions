"""Exact test of the cut criterion with vertex contributions allowed to move."""
from explore import nx
from itertools import product

def instance(g,p):
    n=len(g)
    cuts=[sum((s>>i^s>>j)&1 for i,j in g.edges) for s in range(1<<n)]
    cap=[cuts[p]-cuts[p^s]+s.bit_count() for s in range(1<<n)]
    order=sorted(g,key=lambda i:cap[1<<i])
    return order,cap

def find(order,cap,res):
    def rec(i,sums,path):
        if i==len(order):return path
        v=order[i]
        w=1<<v
        a=max(-cap[s+w]-x for s,x in sums)
        b=min( cap[s+w]-x for s,x in sums)
        for y in sorted(range(a+((res[v]-a)%4),b+1,4),key=abs):
            r=rec(i+1,sums+[(s+w,x+y) for s,x in sums],path+[(v,y)])
            if r is not None:return r
    ret=rec(0,[(0,0)],[])
    return dict(ret) if ret is not None else None

def rescheck(g):
    n=len(g)
    cuts=[sum((s>>i^s>>j)&1 for i,j in g.edges) for s in range(1<<n)]
    best=max(cuts)
    bad=set(range(1<<n))
    for p,val in enumerate(cuts[:1<<(n-1)]):
        if val!=best: continue
        order,cap=instance(g,p)
        missed=set()
        for q in range(1<<n):
            res=[((g.degree(i)+1)%2)+2*(q>>i&1) for i in g]
            if find(order,cap,res) is None:missed.add(q)
        print('p',p,'missed',len(missed),'first',sorted(missed)[:5])
        bad&=missed
    print('missed by every p',bad)

if __name__=='__main__':
    for i in [5452,10987]:
        g=nx.from_graph6_bytes(open('graph8.g6','rb').readlines()[i].strip())
        rescheck(g)
