"""Recompute the full small-size sieve and every exceptional field test.
If no compiled helper is wanted, use the slower Python option --portable.
"""
import ctypes as ct
from pathlib import Path
from time import perf_counter
import os,sys
from recheck_central import g, prime, recompute

def native(limit):
    libs=os.add_dll_directory(str(Path('localmath/gmpy2.libs').resolve()))
    lib=ct.CDLL(str(Path('small6.dll').resolve()))
    step=lib.coefficients6
    step.argtypes=[ct.c_int,ct.c_int,ct.c_char_p,ct.c_char_p]
    size=100000
    a,b=ct.create_string_buffer(size),ct.create_string_buffer(size)
    for n in range(1,limit+1):
        if step(n,size,a,b)!=0: raise ArithmeticError(n)
        yield n,g.mpz(a.value,16),g.mpz(b.value,16)
    libs.close()

def portable(limit):
    A=B=[g.mpz(1)]
    for n in range(1,limit+1):
        A=[n*u+v for u,v in zip(A+[0],[0]+A)]
        B=[n*n*u+v for u,v in zip(B+[0],[0]+B)]
        yield n,A[n-n//2],A[n//2] if n%2 else B[n//2]

def run():
    start=perf_counter()
    lines=Path('central_candidates.txt').read_text(encoding='ascii').splitlines()
    assert len(lines)==16383
    rows=portable if '--portable' in sys.argv else native
    small=[g.mpz(1)]
    for i in range(1,32769):
        small.append(small[-1]*i if prime(i) else small[-1])
    assert small[-1]==g.primorial(32768)
    count=a=b=0
    sample=iter(portable(256))
    for n,x,y in rows(16384):
        assert n==count+1
        count+=1
        if n<=256:assert (n,x,y)==next(sample)
        if n==1:continue
        u=g.gcd(x,small[2*n]//small[n+1])
        v=g.gcd(x,y)
        while (f:=g.gcd(small[2*n],v))>1:v//=f
        k,bits,left,right=lines[n-2].split()
        assert n==int(k) and x.bit_length()==int(bits)
        assert u==int(left,16) and v==int(right,16)
        a+=int(u>1)
        b+=int(v>1)
        if n%1024==0:print('through',n,'near',a,'far',b,'seconds',round(perf_counter()-start,1),flush=True)
    assert (count,a,b)==(16384,3689,1)
    print('PASS integer sieve',count,'near',a,'far',b,flush=True)
    recompute(256)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
