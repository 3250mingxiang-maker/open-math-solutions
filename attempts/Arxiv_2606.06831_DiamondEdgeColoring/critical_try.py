from pipeline_try import ext
from math import comb
for d in range(19,56):
    a=ext(d);k=d*(d+1)//2-a+1;K=d*(d+1)//2;M=d+1;T=d//2-1
    S=[]
    for q in range(1,d*d//16+1):
        l=k-(3*(q+a-1))//2
        for p in range(1,M):
            t=M-p
            if t*(t-1)//2<l:continue
            for r in range(1,T+1):
                if q>r*p: continue
                high=(r*d-2*q)//r
                # at most (td-2l)/r high vertices in T
                high=min(high,(t*d-2*l)//r)
                low=max(0,t-high)
                if r>p and comb(t,2)-comb(low,2)<l:continue
                S.append((q,p,r,t,l,high,low))
    if S:print(d,a,len(S),S[:1])
