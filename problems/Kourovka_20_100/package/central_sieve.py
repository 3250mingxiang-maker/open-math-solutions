"""Save exact obstruction candidates for the balanced-split test in Section 13."""
import ctypes as ct
from pathlib import Path
import os,sys
from time import perf_counter
from math import gcd,isqrt
root=Path(__file__).resolve().parent
path=os.add_dll_directory(str(root/'localmath'/'gmpy2.libs'))
dll=ct.CDLL(str(root/'central_gmp.dll'))
start=dll.begin_sieve
step=dll.sieve_step
start.argtypes=[ct.c_int]
step.argtypes=[ct.c_int]*5+[ct.c_char_p,ct.c_char_p]

def primes(M):
    f=list(range(M+1))
    f[0]=f[1]=1
    for i in range(2,isqrt(M)+1):
        if f[i]==i:f[i*i::i]=[1]*len(f[i*i::i])
    return f

def main(N,output):
    assert 2<=N<=40000 and start(N)==0
    f=primes(2*N)
    size=200000
    a,b=ct.create_string_buffer(size),ct.create_string_buffer(size)
    elapsed=perf_counter()
    count=big=0
    with open(output,'w',encoding='ascii') as out:
        for n in range(1,N+1):
            bits=step(n,f[n+1],f[2*n-1],f[2*n],size,a,b)
            assert bits>=0
            if n==1:continue
            u,v=int(a.value,16),int(b.value,16)
            count+=int(u>1)
            big+=int(v>1)
            print(n,bits,hex(u),hex(v),file=out)
            if n%500==0 or n==N:
                out.flush()
                print(n,'bits',bits,'near rows',count,'large rows',big,'seconds',round(perf_counter()-elapsed,2),flush=True)
    print('PASS exact central sieve through',N,flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main(int(sys.argv[1]),sys.argv[2])
