"""All candidate (block parameter, sign, multiplicity, fixed dimension) profiles."""

def profiles(n,F):
    m=n//2
    for k in range(1,m+1):
        for e in (-1,1):
            if e==1 and k%2==0: continue
            t=m//k
            if k*t==m and F in ('+','-') and (e**t==1)!=(F=='+'):t-=1
            if t: yield k,e,t,n-2*k*t
