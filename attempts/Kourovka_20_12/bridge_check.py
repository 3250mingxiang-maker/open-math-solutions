"""Verify the group-to-CNF step for Round 4. Standard library only.

The structural prefix is checked against the pinned catalogs with the
independent byte-word inspector. Reconstruct every additional variable
and every additional clause. The C++ search is outside the trust base.
"""
if not __debug__: raise RuntimeError('assertions required')
from hashlib import sha256
import json
from prior_audit import relator, inv, clean, F
from table_checks import Inspector, evaluate, catalogue, orbit

def rotate(w,k):
    assert type(k) is int and 0<=k<2*len(w)
    if k>=len(w):
        k-=len(w)
        w=inv(w)
    return w[k:]+w[:k]

def check(size,i,formula,witness,pivot=False):
    steps,base_n,base_m,triangles=json.loads(witness.read_bytes())
    pair=catalogue(size)[i]
    data=evaluate(size,pair,steps)
    assert data and type(base_n) is int and type(base_m) is int
    if pivot:
        assert size==(3,5,4) and i==464
        # x is generator 1. Replace y (generator 4) by t^-1 x^2.
        # For any x,y, setting t=x^2 y^-1 realizes the old tuple.
        sub=bytes([F-4,F+1,F+1])
        def translate(w):
            return clean(b''.join({F+4:sub,F-4:inv(sub)}.get(t,bytes([t])) for t in w))
        data=tuple([translate(w) for w in S] for S in data)
    with formula.open(encoding='ascii') as f:
        q=Inspector(f,size,pair,data,{})
        n,m=q.n,q.m
        assert n>=base_n and m==base_m+3*len(triangles)
        q.n,q.m=base_n,base_m
        q.structural(*orbit(pair),size=size)
        assert q.top==base_n and q.count==base_m
        q.n,q.m=n,m
        ids=list(q.words)
        words=list(q.words.values())
        assert words[0]==b'' and ids==sorted(ids)
        for a,r,b,s,c in triangles:
            assert all(type(t) is int for t in (a,b,c))
            assert 0<a<len(ids) and 0<b<len(ids) and 0<c<=len(ids)
            x=rotate(words[a],r)
            y=rotate(words[b],s)
            z=relator(x+inv(y))
            if c==len(ids):
                assert z and z not in q.index
                ids.append(q.equal(z,b''))
                words.append(z)
            assert z==words[c]
            u,v,w=ids[a],ids[b],ids[c]
            q.expect(-u,-v,w)
            q.expect(-u,-w,v)
            q.expect(-v,-w,u)
        assert n==q.top and q.count==m and next(q.lines,None) is None
    return (n,m,base_n,base_m,len(triangles),sha256(formula.read_bytes()).hexdigest(),
            sha256(witness.read_bytes()).hexdigest())

def mutations(size,i,formula,witness,pivot=False):
    raw=witness.read_bytes()
    rows=formula.read_bytes()
    def reject():
        try:check(size,i,formula,witness,pivot)
        except (AssertionError,ValueError,IndexError,KeyError):return
        raise RuntimeError('bad witness accepted')
    try:
        change=json.loads(raw)
        change[-1][0][1]=10**7
        witness.write_text(json.dumps(change),encoding='ascii')
        reject()
        witness.write_bytes(raw)
        lines=rows.splitlines()
        for t in [1,-1]:
            row=lines[t].split()
            new=lines.copy()
            new[t]=b' '.join([str(-int(row[0])).encode(),*row[1:]])
            formula.write_bytes(b'\n'.join(new)+b'\n')
            reject()
    finally:
        witness.write_bytes(raw)
        formula.write_bytes(rows)
