"""Independent face charge computation. Inputs are numerical tables only.
Use python -B faces.py --cpu for a NumPy replay without CUDA.
"""
from brick import moves,rotate,clauses,d6
from itertools import product
from pathlib import Path
import zipfile,json,numpy as np,sys,hashlib
F=[(0,0),(1,0),(2,0),(2,1),(1,1),(0,1)]
D0=[(0,0)]+moves
def translated(S,u):return [(x+u[0],y+u[1])for x,y in S]
Q=sorted({v for u in D0 for v in translated(F,u)})
G=sorted({v for u in D0 for v in translated(Q,u)})
def incident(p):
    x,y=p
    return [translated(F,(x-a,y-b))for a,b in F if (x-a+y-b)%2==0]
def order(p,f):
    L=[p];A=incident(p)
    for _ in range(3):
        j=f.index(p);r=f[j+1:]+f[:j]
        L.extend(v for v in r if v not in L)
        f=next(t for t in A if t!=f and r[-1] in t)
    assert len(L)==13
    return L
def values():
    with zipfile.ZipFile('Tsujimura.zip') as z:
        raw=z.read('ht-verification/replay/H/certificates/equality/dual18.json')
    d=json.loads(raw);assert d['den']==66220 and d['minimum_star']==9240
    print('dual data SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
    def arr(key,n):
        out=np.zeros(1<<n,dtype=np.int32)
        for k,v in d[key].items():
            assert 0<=int(k)<len(out) and abs(v)<=6000000
            out[int(k)]=v
        return out
    rule,phi=arr('rule',13),arr('phi',16)
    terms=[]
    for p in F:
        for f in incident(p):
            terms.append((2 if f==F else -1,order(p,f)))
    J=[(x,y) for x,y in Q if (x+1,y+1) in Q]
    v=np.arange(1<<16,dtype=np.int64)
    reflect=[J.index((1-x,-y)) for x,y in J]
    rr=sum(((v>>j)&1)<<i for i,j in enumerate(reflect))
    assert len(J)==16 and np.all(phi[rr]+phi==0)
    for i in range(6):
        terms.append((3,J));J=[rotate(v) for v in J]
    base=-3*9240-18*66220*23
    gain=3*66220*55
    specs=[]
    for mirror in (False,True):
        def code(L):return [Q.index((2-x if mirror else x,y))for x,y in L]
        specs.append((code(F),[(c,code(L))for c,L in terms]))
    assert len(clauses(Q))==42
    return base,gain,specs,rule,phi,clauses(Q)
def emit(base,gain,specs,rule,phi,RR):
    # Bound the absolute size of each partial sum by < 2^30.
    assert 2*(abs(base)+6*gain+6_000_000*(24+18)) < 2**30
    code=['extern "C" __global__ void scores(const int* R,const int* P,int* out){',
          ' int x=blockIdx.x*blockDim.x+threadIdx.x;']
    code.append(' if('+'||'.join(f'!(x&{r})' for r in RR)+'){out[x]=1000000000;return;}')
    code.append(f' int s={2*base};')
    for J,terms in specs:
        code.append(f' s+={gain}*__popc(x&{sum(1<<j for j in J)});')
        for c,T in terms:
            k='|'.join(f'(((x>>{j})&1)<<{i})' for i,j in enumerate(T))
            code.append(f' s+=({c})*{"R" if len(T)==13 else "P"}[{k}];')
    code.append('out[x]=s;}')
    return '\n'.join(code)
def gpu_calc(args):
    import sweep,ctypes as ct
    sweep.SOURCE=emit(*args)
    # NVRTC compiles a kernel with the identical entrypoint name.
    sweep.SOURCE=sweep.SOURCE.replace('void scores','void step')
    CUDA=sweep.Cuda()
    ok=sweep.ok;c=CUDA.c
    out=np.empty(1<<24,np.int32)
    ptr=[ct.c_void_p() for _ in range(3)]
    for j,(p,a) in enumerate(zip(ptr,[args[3],args[4],out])):
        ok(c.cuMemAlloc_v2(ct.byref(p),ct.c_size_t(a.nbytes)))
        if j<2:ok(c.cuMemcpyHtoD_v2(p,ct.c_void_p(a.ctypes.data),ct.c_size_t(a.nbytes)))
    params=(ct.c_void_p*3)(*[ct.addressof(p)for p in ptr])
    ok(c.cuLaunchKernel(CUDA.fn,1<<16,1,1,256,1,1,0,None,params,None))
    ok(c.cuMemcpyDtoH_v2(ct.c_void_p(out.ctypes.data),ptr[2],ct.c_size_t(out.nbytes)))
    for p in ptr:ok(c.cuMemFree_v2(p))
    return out
def cpu_calc(args):
    base,gain,specs,R,P,RR=args
    out=np.full(1<<24,10**9,np.int32)
    for a in range(0,len(out),2**17):
        w=np.arange(a,a+2**17,dtype=np.int32)
        for r in RR:w=w[w&r!=0]
        def proj(J):return sum(((w>>j)&1)<<i for i,j in enumerate(J))
        s=np.full(len(w),2*base,np.int64)
        for J,terms in specs:
            s+=gain*np.bitwise_count(proj(J)).astype(np.int64)
            for c,T in terms:s+=c*(R if len(T)==13 else P)[proj(T)]
        out[w]=s
    return out

def star_input(out):
    assert len(G)==54 and len(Q)==24 and len(clauses(G))==156
    print('face words',int(np.sum(out<10**9)),'min',out.min(),'max',out[out<10**9].max(),
          'sha256',hashlib.sha256(out).hexdigest())
    with open('stars.in','w') as h:
        for d in D0:print(sum(1<<G.index(v) for v in translated(Q,d)),file=h)
        print(*clauses(G),file=h)
        # For canonical representatives
        for p in d6(G):print(*p,file=h)
    out.tofile('energy.bin')
if __name__=='__main__':
    A=values()
    out=cpu_calc(A) if '--cpu' in sys.argv else gpu_calc(A)
    star_input(out)
