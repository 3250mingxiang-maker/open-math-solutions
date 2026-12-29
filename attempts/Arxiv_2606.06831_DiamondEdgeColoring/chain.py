"""A connected conflict core of unbounded order built from five-partite blocks."""
from itertools import combinations

def verify(s=18, copies=3):
    assert s>=18 and copies>=2
    n=5*s*copies
    N=[set() for _ in range(n)]
    F=[set() for _ in range(n)]
    color={}
    def vertex(block,part,k):
        return (5*block+part)*s+k
    def add(x,y,c,internal):
        assert x!=y and y not in N[x]
        N[x].add(y)
        N[y].add(x)
        color[min(x,y),max(x,y)]=c
        if internal:
            F[x].add(y)
            F[y].add(x)
    for b in range(copies):
        for pair,(i,j) in enumerate(combinations(range(5),2)):
            for a in range(s):
                for k in range(s):
                    add(vertex(b,i,a),vertex(b,j,k),
                        (10*(b%2)+pair)*s+(a+k)%s,True)
    for b in range(copies-1):
        a,x = vertex(b,0,1),vertex(b,1,1)
        c,y = vertex(b+1,0,0),vertex(b+1,1,0)
        for i,(u,v) in enumerate([(a,c),(a,y),(x,c)]):
            add(u,v,20*s+i,False)
        assert c in N[a] and y in N[a] and c in N[x]
        assert x in F[a] and y in F[c]
    d=max(map(len,N))
    assert d==4*s+2 and all(len(row)==4*s for row in F)
    K=d*(d+1)//2
    g=d*d//32
    def label(x,y):
        return color[min(x,y),max(x,y)]
    low=n*n
    high=0
    count=0
    S=[N[x]|{x} for x in range(n)]
    for x in range(n):
        assert len({label(x,y) for y in N[x]})==len(N[x])
        for y in N[x]:
            if x>=y:continue
            book=[label(x,y)]
            for z in N[x]&N[y]:
                book.extend((label(x,z),label(y,z)))
            assert len(book)==len(set(book))
            if y not in F[x]:continue
            count+=1
            W=S[x]&S[y]
            P=S[x]^S[y]
            h=sum(len(F[z]&W) for z in W)//2 + sum(len(F[z]&P) for z in W)
            low=min(low,h)
            high=max(high,h)
    assert count==10*s*s*copies
    assert low==9*s*s+2*s-1 and high==low+1
    assert low>K+g and 20*s+3<=K and len(set(color.values()))==20*s+3
    print(f"PASS n={n} d={d} m={len(color)} core_edges={count} K={K} g={g}"
          f" min_closed={low} max_closed={high} colors={20*s+3}")
if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()
