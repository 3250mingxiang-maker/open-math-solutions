if not __debug__:
    raise RuntimeError("assertions required")

from portable import slow_refine
import ctypes as ct
import os
from replay import pivot_image, check_batch
from pathlib import Path
lib=ct.CDLL(str(Path(__file__).resolve().with_name("consequences.dll" if os.name == "nt" else "consequences.so")))
lib.implications.argtypes=[ct.c_int,ct.c_char_p,ct.c_int,ct.POINTER(ct.c_int)]
lib.implications.restype=ct.c_int
def encoded(ws):
    return b''.join(bytes(c+64 for c in w)+b'\0' for w in ws)
def learn(self):
    ws,ids=zip(*self.base)
    assert ws[0]==()
    s=encoded(ws)
    cap=128*len(ws)
    while True:
        out=(ct.c_int*(cap*3))()
        n=lib.implications(len(ws),s,cap,out)
        if n<=cap:break
        cap=n
    for j in range(0,n*3,3):
        p,x,y=ws[-out[j]],ws[-out[j+1]],ws[out[j+2]]
        if pivot_image(p,x)!=pivot_image(p,y):raise ValueError("Native equivalence failed replay")
        self.add(-ids[-out[j]],-ids[-out[j+1]],ids[out[j+2]])
lib.batch.argtypes=[ct.c_int,ct.c_char_p,ct.c_int,ct.POINTER(ct.c_int),ct.c_int,ct.POINTER(ct.c_int)]
lib.batch.restype=ct.c_int
def fast_refine(self, fallback=slow_refine, limit=100000, report=None):
    ws,ids=zip(*self.base)
    assert ws[0]==()
    s=encoded(ws)
    lookup={i:j for j,i in enumerate(ids) if j}
    cap=12*len(ids)
    out=(ct.c_int*cap)()
    for iteration in range(limit):
        if report is not None and iteration and iteration % 5000 == 0:
            report(iteration, self.slow, len(self.cnf))
        if not self.solver.solve():return iteration
        model=self.solver.get_model()
        pos=[lookup[i] for i in model if i in lookup]
        nums=(ct.c_int*len(pos))(*pos)
        n=lib.batch(len(ws),s,len(pos),nums,cap,out)
        if not n:
            self.slow+=1
            fallback(self)
            continue
        j=0
        while j<n:
            i,m=out[j],out[j+1];j+=2
            if i in pos or not all(p in pos for p in out[j:j+m]):
                raise RuntimeError('Invalid implication')
            check_batch([ws[p] for p in out[j:j+m]],ws[i])
            self.add(ids[i],*(-ids[p] for p in out[j:j+m]))
            j+=m
    raise RuntimeError('Iteration limit')
