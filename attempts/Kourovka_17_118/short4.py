"""Search for a short integral version of the two small identities.
The independent verifier needs neither SciPy nor this generator."""
from mask4 import *
from scipy.optimize import milp, LinearConstraint, Bounds
import json,warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected')
for m,den in [(4,6),(6,60)]:
    D=diagrams(m)
    K,A=maskA(m,D)
    h=len(D);e=np.eye(len(A),dtype=np.int64)[-1]
    AA=np.column_stack([A,-A])
    res=milp(np.ones(2*h),integrality=np.ones(2*h),constraints=LinearConstraint(AA,den*e,den*e),options={'threads':1,'time_limit':40,'mip_rel_gap':0.05})
    print(m,res.message,res.fun,flush=True)
    if res.x is not None:
        x=np.rint(res.x[:h]-res.x[h:]).astype(np.int64)
        assert np.array_equal(A@x,den*e)
        print({d:int(c) for d,c in zip(D,x) if c},flush=True)
    else:
        import sympy as sp
        M=sp.Matrix(A)
        J=M.rref()[1]
        v=M[:,list(J)].gauss_jordan_solve(sp.Matrix(e))[0]
        den=int(sp.ilcm(*[c.q for c in v]))
        x=np.zeros(h,dtype=np.int64)
        for j,c in zip(J,v):x[j]=int(c*den)
    assert np.array_equal(A@x,den*e)
    with open('base'+str(m)+'.json','w') as f:
        json.dump(dict(m=m,den=den,terms={d:int(c) for d,c in zip(D,x) if c}),f,indent=2)
