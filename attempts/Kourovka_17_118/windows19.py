"""Standalone second check. Compile windows19.c. Python standard library only."""
from pathlib import Path
import json, gzip, os, ctypes as ct, time, hashlib
if not __debug__:raise SystemExit('Assertions required.')
t=time.perf_counter()
def elapsed():return round(time.perf_counter()-t,2)
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/('windows19.dll' if os.name=='nt' else 'windows19.so')))
N=2858856
assert lib.prepare()==N
raw=(here/'det19.json.gz').read_bytes()
print('sha256',hashlib.sha256(raw).hexdigest(),flush=True)
L=json.loads(gzip.decompress(raw))
v=bytearray()
for s,k in L:
    assert sorted(s)==list('0123456789abcdefgh') and type(k) is int and 0<k<7
    v.extend(int(i,18) for i in s)
    v.append(k)
assert 0<len(L)<50000
nnz=lib.unpack(len(L),(ct.c_ubyte*len(v)).from_buffer_copy(v))
assert 0<nnz<=N
print('nonzero orbits',nnz,'support',nnz*6,'seconds',elapsed(),flush=True)
total=0
for offset in range(13):
    errors=(ct.c_uint32*19)()
    checked=lib.window(offset,errors)
    assert checked==18-offset and not any(errors),(offset,checked,list(errors))
    total+=checked-5
    print('left context',offset,'lengths 1 through',checked,'errors',sum(errors),'seconds',elapsed(),flush=True)
assert total==91
print('PASS',total,'windows of length at least six,',total*N,'orbit tests, covering',total*N*6,'words with windows.')
