"""Round 5. Simultaneous use of all mandatory replacement matchings."""
if not __debug__: raise RuntimeError('assertions required')
from itertools import product, combinations, permutations
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
import json
import bridge_search as br
from active_tables import parse, cells
from audit_five import parse as full
import matching_four as mf
from small_triples import inverse, canonical, Search
from avoid_search import reduced
from verify_cycle import amenable

MIX=br.MIX; FOUR=br.FOUR
r,m,c=range(3),range(5),range(4)
def edges(n,h):return [((i,j),(k,l)) for i,k in combinations(range(n),2) for j,l in permutations(range(h),2)]
@lru_cache(None)
def forests():
    out=set()
    for s,t,*_ in json.loads(Path('five-grids.json').read_bytes()):
        if t!='forest':continue
        for f,g in product(permutations(r),permutations(m)):
            fs=frozenset(tuple(sorted((f[i],g[j]) for i,j in e)) for e in full(s))
            if ((0,0),(1,1)) in fs:out.add(fs)
    return out
@lru_cache(None)
def patterns():return mf.catalog()

class Trial(Search):
    def gate(self,*L):
        # A conjunction.
        k=self.pool.id()
        for i in L:self.add(-k,i)
        self.add(k,*(-i for i in L))
        return k
    def either(self,L):return -self.gate(*(-i for i in L))
    def twice(self,L):
        for j in range(len(L)):self.add(*L[:j],*L[j+1:])
        self.add(*L)
    def start(self,size,inp,pair):
        A,B,C=inp[:3];self.args=inp
        for S in A,B,C:
            for a,b in combinations(S,2):self.add(-self.eq(a,b))
        for S in A,C:
            self.add(*(-self.eq(a+b,b+a) for a,b in combinations(S[1:],2)))
        W=Counter(reduced(a+b+c) for a,b,c in product(A,B,C))
        for x in W:
            if W[x]==1:self.add(*sorted({self.eq(x,y) for y in W if x!=y}))
        self.U={}
        self.act={}
        self.dbl={}
        for side,(marks,L,M,R,end) in enumerate(br.tc.directions(size,inp,pair)):
            @lru_cache(None)
            def hit(i,j,k):
                p=L[i]+M[j]+R[k]
                return self.gate(*sorted({-self.eq(p,x+y+z) for x,y,z in product(L,M,R) if z!=R[k]}))
            for e in edges(len(L),len(M)):
                (i,j),(h,l)=e
                v=self.eq(L[i]+M[j],L[h]+M[l])
                self.dbl[side,e]=v
                if size==MIX and side==0:continue
                if size==FOUR:continue
                if e not in self.needed:continue
                cuts=[-self.eq(L[i]+M[j],a+b) for u,a in enumerate(L) if u not in (i,h) for b in M]
                ok=self.gate(v,*cuts)
                t=[self.gate(ok,hit(i,j,k)) for k in range(len(R))]
                self.U[side,e]=t
                self.act[side,e]=self.either(t)
            for e in cells(marks):
                (i,j),(h,l)=e
                self.add(self.dbl[side,e])
                for u,a in enumerate(L):
                    if u!=i and u!=h:
                        for b in M:self.add(-self.eq(L[i]+M[j],a+b))
                self.add(*(hit(i,j,k) for k in range(len(R))))
        self.W=sorted(W)
    def trans(self):
        seen=set()
        for x,y,z in combinations(self.W,3):
            u=tuple(sorted((self.eq(x,y),self.eq(y,z),self.eq(x,z))))
            if u[0]==1 or u in seen:continue
            seen.add(u)
            if u[0]==u[1]:self.add(-u[0],u[2])
            elif u[1]==u[2]:self.add(-u[1],u[0])
            else:self.triangle(*u)
    def mixed(self,inp,pair,exact_active=False):
        A,B,C=inp[:3]
        L=frozenset(cells(pair[0]));D=frozenset(cells(pair[1]))
        opts=patterns()[L]
        assert mf.middle(D) in opts
        matches=sorted({tuple(sorted(d)) for q in opts for d in mf.edges(q)})
        self.needed={e for z in matches for e in z}
        self.start(MIX,inp,pair)
        allowed=[T for T in forests() if T>=L]
        assert allowed
        curr=set.union(*map(set,allowed))
        for e in edges(3,5):
            if e not in curr:self.add(-self.dbl[0,e])
        alt=sorted(curr-L)
        for e,f in combinations(alt,2):self.add(-self.dbl[0,e],-self.dbl[0,f])
        if L not in allowed:self.add(*(self.dbl[0,e] for e in alt))
        for u in combinations(r,2):
            poss=[]
            for e in sorted(curr):
                if mf.pair(e)!=u:continue
                (i,j),_=e
                for k in c:
                    bad={self.eq(A[i]+B[j]+C[k],x+y+z) for x,y,z in product(A,B,C) if z!=C[k]}
                    poss.append(self.gate(self.dbl[0,e],*(-g for g in sorted(bad))))
                    if exact_active and e not in L:self.add(-poss[-1])
            self.twice(poss)
        for e in sorted(D):
            # Every fixed edge either has two partners or a replacement.
            other=self.either([self.gate(self.act[1,x],self.act[1,y]) for x,y in matches if e!=x and e!=y])
            U=self.U[1,e]
            self.add(*U)
            for k in r:self.add(other,*U[:k],*U[k+1:])
        # Any two active exact double labels on disjoint supports must be compatible.
        for e,f in combinations(sorted(self.needed),2):
            if set(mf.pair(e))&set(mf.pair(f)):continue
            if (e,f) not in matches:self.add(-self.act[1,e],-self.act[1,f])
        self.allowed=(len(allowed),len(matches))
        self.trans()
        return self
def make(i):
    pair=parse(br.table_file(MIX).read_text().splitlines()[i])
    inp,steps=br.tc.simplify(MIX,pair)
    v=Trial().mixed(inp,pair)
    return v,steps

def run(v,limit,verbose=False,girth=False,additional=None,fallback=None):
    import ctypes as ct
    from time import monotonic
    tic=monotonic()
    I=br.I; lib=br.lib
    ids=list(v.rel.values());ws=list(v.rel.keys());n=len(ids)
    tri=[]; barred=[]
    A=v.args[0]
    gens=sorted(set(abs(t) for w in A for t in w))
    short=set()
    if girth:
        for n0 in (4,6,8):
            for q in product(range(3),repeat=n0):
                if any(q[i]==q[i-1] for i in range(n0)):continue
                short.add(canonical(tuple(x for i,j in enumerate(q) for x in (inverse(A[j]) if i%2 else A[j]))))
        assert () not in short
    def guard(w,i):
        if w in short or (w and len(w)<=12 and len(gens)==2 and set(map(abs,w))<=set(gens) and amenable(tuple((gens.index(abs(t))+1)*(1 if t>0 else -1) for t in w))) or (additional and additional(w)):
            barred.append(i);v.solver.add_clause([-i])
    def rot(w,n):
        if n>=len(w):n-=len(w);w=inverse(w)
        return w[n:]+w[:n]
    for w,i in v.rel.items():guard(w,i)
    b=lib.bridge_init(n,br.encoded(ws));out=(I*5000)()
    idx={x:i for i,x in enumerate(ids)}
    v.barred=barred
    try:
        for it in range(limit+1):
            if not v.solver.solve():return tri,it
            if it==limit:return None,it
            pos=[idx[x] for x in v.solver.get_model() if x in idx]
            nums=(I*len(pos))(*pos)
            if verbose and it in (0,100,500,1000,3000,6000,10000):print('step',it,len(tri),len(ids),len(barred),len(pos),round(monotonic()-tic,2),flush=True)
            trials=[(7,4,50,14),(12,10,100,14),(18,25,400,14)]
            if not fallback:trials.append((26,30,1200,14))
            for wid,dep,vis,hits in trials:
                k=lib.bridge_run(b,len(pos),nums,wid,dep,vis,hits,1000,out)
                if k:break
            if k<=0:
                if fallback and fallback(v,ws,ids,[x for x in pos if 0<x<n],it):continue
                print('STALLED',it,len(pos),flush=True)
                if additional:
                    Path('.work/stall64.json').write_text(json.dumps([v.args[:3],[ws[i] for i in pos],ws[:n]]))
                return None,it
            for j in range(k):
                step=out[5*j:5*j+5]
                x,h,y,s,z=step
                if z==len(ids):
                    ids.append(v.pool.id());idx[ids[-1]]=z
                    w=canonical(rot(ws[x],h)+inverse(rot(ws[y],s)))
                    ws.append(w);guard(w,ids[z])
                v.triangle(ids[x],ids[y],ids[z])
                tri.append(step)
    finally:
        lib.bridge_free(b)
        v.solver.delete()
if __name__=='__main__':
    import sys
    from time import monotonic
    for i in map(int,sys.argv[2:]):
        t=monotonic()
        v,steps=make(i)
        print('CASE',i,v.allowed,len(v.cnf),len(v.rel),flush=True)
        n,m0=v.pool.top,len(v.cnf)
        tri,it=run(v,int(sys.argv[1]),True)
        if tri is not None:
            Path('.work/try5-'+str(i)+'.json').write_text(json.dumps([steps,n,m0,v.barred,tri],separators=(',',':')))
        print(i,('OPEN' if tri is None else 'DONE'),it,len(v.cnf),len(v.barred),round(monotonic()-t,3),flush=True)
