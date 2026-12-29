"""Optional C acceleration of search19.py with a fresh direct check of any solution."""
from search19 import *
import ctypes as ct
from pathlib import Path
import json

def fast(a,b,separate,inputs):
    words=sorted(candidates(a,b,separate))
    assert len(words)==len(set(words))
    print(f'prefix={a} suffix={b} separated={separate} columns={len(words)} '
          f'inputs={len(inputs)}',flush=True)
    lib=ct.CDLL(str(Path(__file__).resolve().with_name('sparse7.dll' if os.name=='nt' else 'sparse7.so')))
    lib.add_batch.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p]
    lib.result_vector.argtypes=[ct.c_void_p]
    lib.result_vector.restype=None
    assert lib.reset_matrix(len(words))==0
    pos,N=norm_table(words,inputs)
    target=np.array([all(w.count(a)%7 for a in 'xyz') for w in inputs],dtype=np.int32)
    zeros=np.zeros_like(target)
    assert target[0]
    print('Ranks by window length 6 to 18:',end=' ',flush=True)
    for length in range(6,19):
        for i in range(19-length):
            j=i+length
            groups={}
            for col,w in enumerate(words):
                groups.setdefault((w[:i],w[j:]),[]).append((col,pos[w[i:j]]))
            for context,terms in groups.items():
                r,h=zip(*terms)
                cols=np.array(r,dtype=np.int32)
                entries=np.ascontiguousarray(N[list(h),:],dtype=np.int16)
                rhs=target if length==18 else zeros
                ans=lib.add_batch(len(terms),len(inputs),cols.ctypes.data,
                                  entries.ctypes.data,rhs.ctypes.data)
                assert ans>=0
                if ans>0:
                    print(f'INCONSISTENT at {inputs[ans-1]}, rank {lib.get_rank()}',flush=True)
                    return
                if length<18 and lib.get_rank()==len(words):
                    print(f'INCONSISTENT at window {length}, full homogeneous rank {len(words)}',flush=True)
                    return
        print(lib.get_rank(),end=' ',flush=True)
    print()
    sol=np.zeros(len(words),dtype=np.int32)
    lib.result_vector(sol.ctypes.data)
    coeff={w:int(c) for w,c in zip(words,sol) if c}
    print('SUBSYSTEM consistent, support',len(coeff),flush=True)
    check(inputs,coeff)
    Path('subsystem19.json').write_text(json.dumps(dict(a=a,b=b,separated=separate,inputs=inputs,
        rank=lib.get_rank(),coefficients=coeff),indent=2)+'\n',encoding='ascii')
    more=input_words(32)
    if any(w not in inputs for w in more):
        check(more,coeff,required=False)

def check(inputs,coeff,required=True):
    """Fresh substitution into all the stated equations, independent of C elimination."""
    words=list(coeff)
    pos,N=norm_table(words,inputs)
    target=np.array([all(w.count(a)%7 for a in 'xyz') for w in inputs],dtype=np.int32)
    count=0
    for length in range(6,19):
        for i in range(19-length):
            j=i+length
            rows={}
            for w,c in coeff.items():
                ctx=(w[:i],w[j:])
                if ctx not in rows: rows[ctx]=np.zeros(len(inputs),dtype=np.int32)
                rows[ctx]+=c*N[pos[w[i:j]]]
            for ctx,row in rows.items():
                errors=np.where((row-(target if length==18 else 0))%7!=0)[0]
                if len(errors):
                    h=errors[0]
                    print(f'REJECTED on input {inputs[h]}, context {ctx}, '
                          f'observed {row[h]%7}, expected {target[h] if length==18 else 0}',flush=True)
                    assert not required
                    return False
                count+=len(inputs)
    print(f'PASS {count} relevant equations on {len(inputs)} inputs only',flush=True)
    return True

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions.')
    if len(sys.argv)>1:
        a,b,s,n=map(int,sys.argv[1:])
        fast(a,b,bool(s),input_words(n))
    else:
        for a,b,s,n in [(4,4,0,1),(3,3,1,1),(2,2,1,6),(2,2,1,32)]:
            fast(a,b,bool(s),input_words(n))
