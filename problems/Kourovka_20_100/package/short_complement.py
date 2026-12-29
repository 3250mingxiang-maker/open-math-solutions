"""All-prime certificate when the complementary interval is short.
For each possible zero coefficient use q and -q, hence one gcd. Every
successful odd prime q forces q | p-1. The product grows past p-1.
"""
import sys
from math import gcd,prod,isqrt
from collections import Counter
from pathlib import Path
from time import perf_counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'localmath'))
from flint import fmpz_mod_poly_ctx,ctx
ctx.threads=1

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
def coefficients(d,q,N):
    R=fmpz_mod_poly_ctx(N)
    row=[R([1,pow(i,q,N)]) for i in range(1,d+1)]
    while len(row)>1:
        row=[a*b for a,b in zip(row[::2],row[1::2])]+([row[-1]] if len(row)%2 else [])
    return row[0]
def audit(bound,cutoff=16384):
    assert 1<=bound<=cutoff
    qs=[q for q in range(3,cutoff+1,2) if prime(q)]
    small=2*prod(qs)
    E=[1];counts=Counter()
    max_bit=max_q=0
    start=perf_counter()
    for d in range(1,bound+1):
        E=[a+d*b for a,b in zip(E+[0],[0]+E)]
        for j in range(1,d//2+1):
            counts['cases']+=1
            N=gcd(E[j],E[d-j])
            while N>1:
                a=gcd(N,small)
                if a==1:break
                N//=a
            if N==1:continue
            counts['gcd>1']+=1
            max_bit=max(max_bit,N.bit_length())
            forced=2
            for q in qs:
                f=coefficients(d,q,N)
                counts['tests']+=1
                if gcd(N,int(f[j]),int(f[d-j]))==1:
                    forced*=q
                else:counts['skipped']+=1
                max_q=max(max_q,q)
                if forced>=N:break
            assert forced>=N,(d,j,N,forced)
        if d%32==0 or d==bound:
            print('d',d,'max bits',max_bit,'max q',max_q,dict(counts),'seconds',round(perf_counter()-start,2),flush=True)
    print('PASS for d <=',bound,'and p >',cutoff,flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    audit(int(sys.argv[1]))
