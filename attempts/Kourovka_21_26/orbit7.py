"""Finite-geometry stress test for the cubic GF(7) lifting lemma.

One family is the single orbit with exactly one cube label +1
in the free locus of the full 3-Sylow in GL(3,7).
The other ranges over all axes, all complementary planes, and *every* choice
of four directions in the plane. Test all relative translations. Intersection
counts via int8 x int8 -> int32 CUDA GEMM, with a pure NumPy cross-check.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='2'
os.environ.setdefault('CUDA_CACHE_PATH',os.path.join(os.path.dirname(os.path.abspath(__file__)),'cuda_cache'))
import torch
import numpy as np
from itertools import combinations,product
import json
torch.set_num_threads(2)
torch.set_num_interop_threads(1)
torch.cuda.set_per_process_memory_fraction(0.12,0)

def test():
    F=np.array(list(product(range(7),repeat=3)),dtype=np.int16)
    L=F[(F!=0).any(1) & (F[np.arange(343),(F!=0).argmax(1)]==1)]
    assert len(L)==57
    dirs=np.array(list(combinations(range(8),4)),dtype=int)
    choose=np.zeros((70,8),dtype=np.int8)
    choose[np.arange(70)[:,None],dirs]=1
    cubes=((F[:,None,:]-F[None,:,:])%7)**3%7
    B=((cubes!=0).all(2) & ((cubes==1).sum(2)==1)).astype(np.int8)
    assert (B.sum(0)==81).all()
    # For a fixed axis, the 8 planes containing it partition all non-axis
    # points. Delete the complementary plane from a union of four such parts.
    dot=L@L.T%7
    points=L@F.T%7
    branches=[]
    for i in range(57):
        union=(choose@(points[dot[i]==0]==0).astype(np.int8))==1
        flags=points[dot[i]!=0]!=0
        row=(flags[:,None,:]&union[None,:,:]).reshape(-1,343).astype(np.int8)
        assert (row.sum(axis=1)==144).all()
        branches.append(row)
    A=np.concatenate(branches,axis=0)
    assert A.shape==(195510,343)
    size=352
    dev_B=torch.as_tensor(np.pad(B,((0,9),(0,9))).copy(),device='cuda')
    hist=np.zeros(145,dtype=np.int64)
    best=(999,-1,-1)
    bs=8192
    for start in range(0,len(A),bs):
        row=A[start:start+bs]
        row_pad=np.pad(row,((0,(-len(row))%16),(0,size-343)))
        vals=torch._int_mm(torch.as_tensor(row_pad,device='cuda'),dev_B)[:len(row),:343].cpu().numpy()
        assert vals.dtype==np.int32 and vals.min()>=0 and vals.max()<=144
        for j in (0,len(row)//2,len(row)-1):
            assert np.array_equal(row[j].astype(np.int32)@B,vals[j])
        hist += np.bincount(vals.ravel(),minlength=145)
        i,j=np.unravel_index(int(vals.argmin()),vals.shape)
        best=min(best,(int(vals[i,j]),start+int(i),int(j)))
    val,i,j=best
    assert int(hist.sum())==195510*343 and val==int((A[i]&B[:,j]).sum())
    print("minimum",val)
    assert int(hist@np.arange(145))==len(A)*144*81
    u,b=divmod(i,49*70)
    c,d=divmod(b,70)
    record=dict(cases=int(hist.sum()),minimum=val,maximum=int(np.flatnonzero(hist)[-1]),
                axis=L[u].tolist(),complement_normal=L[dot[u]!=0][c].tolist(),
                plane_normals=L[dot[u]==0][dirs[d]].tolist(),shift=F[j].tolist(),
                cuda_peak_reserved=int(torch.cuda.max_memory_reserved()))
    print(record,flush=True)
    record['histogram']={str(k):int(x) for k,x in enumerate(hist) if x}
    with open('orbit7.json','w',encoding='utf8') as f:
        json.dump(record,f,indent=2)

if __name__=='__main__':
    test()
