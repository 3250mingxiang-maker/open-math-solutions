from det_search import *
lib=ct.CDLL(str(Path('twelve7.dll').resolve()))
def twelve():
    for n in range(12,19):
        for P in parts(n,12):
            assert P[:6]==(1,)*6
            yield tuple('1'+'2'*(j-1) for j in P[6:])+('2'*(18-n),)
def row12(bag,d,test=None):
    m=[];w=[];v=[]
    for x in bag[:-1]:
        E=expand(x)
        m.extend((len(x),len(E),0));w.extend(E);v.extend(E.values())
    m.extend([len(bag[-1]),int(bag[-1] or '0',3)])
    A=np.array(m,dtype=np.uint32);B=np.array(w,dtype=np.uint32);C=np.array(v,dtype=np.uint8)
    u=z8(d if test is None else 1)
    assert lib.row12(ptr(A),ptr(B),ptr(C),ptr(u),ptr(test))>=0
    return u
if __name__=='__main__':
    tag='run'+sys.argv[1]+'_'
    t=perf_counter()
    T=np.load(tag+'tables.npy')
    d=len(T)
    assert lib.make(d,ptr(T))==d
    a=[]
    for r in twelve():
        a.append(row12(r,d))
        print(r,np.count_nonzero(a[-1]),round(perf_counter()-t,2),flush=True)
    np.save(tag+'twelve',np.vstack(a))
