from math import gcd, isqrt
from explore import prime
def permanent(X,p):
    n=len(X)
    T=[0]*(1<<n)
    T[0]=1
    for x in X:
        row=[pow(x,j,p) for j in range(n)]
        # descending by popcount not needed for clean layer
        N=[0]*(1<<n)
        for mask, v in enumerate(T):
            if v:
                free=((1<<n)-1)^mask
                while free:
                    b=free & -free
                    free ^= b
                    N[mask|b] += row[b.bit_length()-1]*v
        T=[t%p for t in N]
    return T[-1]
if __name__=='__main__':
    for n in range(2,17):
        fails, bad0 = [],[]
        for p in range(n+2, 36):
            if not prime(p):continue
            row=list(range(1,n+1))
            if permanent(row,p): continue
            bad0.append(p)
            if not any(permanent([pow(x,k,p) for x in row],p) for k in range(2,p-1) if gcd(k,p-1)==1):
                fails.append(p)
        print(n,bad0,fails,flush=True)
