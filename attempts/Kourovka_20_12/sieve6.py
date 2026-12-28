from check_six import DD,structure, F
def propagate(i,opts):
    """One bit per possible character. Denied[l] is a set of candidates
    for which literal l is necessarily false. Removing a candidate is
    allowed only when a whole clause is necessarily false.
    """
    p,data,_=structure(i,[],'twice')
    assert data[1]==[b'',b'g',b'h',b'i'] and data[0][2]==b'j' and data[2][2]==b'a'
    assert all(h==i for h,*_ in opts)
    size=len(opts)
    active=(1<<size)-1
    denied=[0]*(2*p.count+1)
    masks={}
    for n,w in p.words.items():
        v=tuple(w.count(F+j)-w.count(F-j) for j in range(1,6))
        if v not in masks:
            a,b,c,e,f=v
            bits=bytearray((size+7)//8)
            for h,(_,t,x,y,d,w0,z) in enumerate(opts):
                if (a*x+b*y+c*d+e*w0-f*z)%t:bits[h//8]|=1<<(h%8)
            masks[v]=int.from_bytes(bits,'little')
        denied[n]=masks[v]
    assert all(1<=abs(l)<=p.count for row in p.rows for l in row)
    # For the scanned clause prefix, zero and one encode at most
    # zero and at most one literal whose falsity is not yet known.
    while active:
        changed=False
        for row in p.rows:
            zero=one=active
            for l in row:
                one=(one&denied[l])|zero
                zero&=denied[l]
                if not one:break
            if not one:continue
            active&=~zero
            one&=active
            if not one:continue
            for l in row:
                force=one&~(denied[l]|denied[-l])
                if force:
                    denied[-l]|=force
                    changed=True
        if not changed:break
    return [q for h,q in enumerate(opts) if (active>>h)&1]

def filter_rows(rows):
    grouped={i:[] for i in DD}
    for line in rows:
        q=tuple(map(int,line.split()))
        grouped[q[0]].append(q)
    final=[]
    for i in DD:
        final.extend(' '.join(map(str,q)) for q in propagate(i,grouped[i]))
    return final
