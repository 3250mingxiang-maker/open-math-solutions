"""Two surviving collisions at each outer factor. See solution.md for coverage."""
if not __debug__:
    raise RuntimeError("assertions required")

from itertools import permutations, combinations, combinations_with_replacement, product
from time import monotonic
from collections import defaultdict, Counter
import argparse
from small_triples import inverse
from pysat.solvers import Solver

def anchors(n,m):
    oriented = list(permutations(range(m),2))
    # A star with two distinct leaves, or two disjoint edges.
    for u,v in combinations(oriented,2):
        yield (0,u,v)
    if n>=4:
        for u,v in combinations_with_replacement(combinations(range(m),2),2):
            yield (1,u,v)

def relabel(data,perm):
    disjoint,u,v=data
    def act(ij):
        p,q = map(perm.__getitem__,ij)
        return (min(p,q),max(p,q)) if disjoint else (p,q)
    return (disjoint, *sorted((act(u),act(v))))

def shapes(l,m,r):
    ps=list(permutations(range(m)))
    seen=set()
    for left in anchors(l,m):
        if any(relabel(left,p)<left for p in ps):
            continue
        stabilizer=[p for p in ps if relabel(left,p)==left]
        for right in anchors(r,m):
            if any(relabel(right,p)<right for p in stabilizer):
                continue
            if (left,right) in seen: continue
            if l==r:
                seen.update((relabel(right,p),relabel(left,p)) for p in ps)
            yield left,right

def normalize(l,m,r,left,right):
    B=[()]+[(i,) for i in range(1,m)]
    gen=iter(range(m,l+m+r))
    def outer(n,anchor,rev):
        disjoint,u,v=anchor
        # After reversal, the outer coordinates are c^-1 and middle b^-1.
        D=list(map(inverse,B)) if rev else B
        A=[()]
        active=[]
        for idx,(i,j) in enumerate((u,v)):
            a=0
            if idx and disjoint:
                a=len(A)
                A.append((next(gen),))
            active.append((a,i,len(A),j))
            A.append(A[a]+D[i]+inverse(D[j]))
        A.extend((next(gen),) for _ in range(n-len(A)))
        return list(map(inverse,A)) if rev else A,active
    A,alpha=outer(l,left,False)
    C,beta=outer(r,right,True)
    return A,B,C,alpha,beta


def reduced(word):
    st=[]
    for t in word:
        if st and st[-1]==-t:st.pop()
        else:st.append(t)
    return tuple(st)

from small_triples import Search

import os
if os.environ.get('KOUROVKA_NATIVE') == '1':
    from word_oracle import learn, fast_refine
else:
    from portable import learn, fast_refine

def cover(self, A,B,C,aa,cc,cells,w):
    # Literal at (a,b,c) is allowed only if no mate changes c (reversed for BC).
    for side,E,L,R in ((0,aa,A,C),(2,cc,list(map(inverse,C)),list(map(inverse,A)))):
        D=B if side==0 else list(map(inverse,B))
        def cell(i,j,k):return (i,j,k) if side==0 else (k,j,i)
        def axis(u):
            v=reduced(u)
            return min(v,inverse(v))
        def slope(i,j):
            return axis(L[i]+inverse(L[j]))
        if len(L) <= 4 and (len(L) < 4 or self.separate_axes):
            s1=slope(E[0][0],E[0][2])
            s2=slope(E[1][0],E[1][2])
            self.add(-self.eq(s1,s2))
            self.add(-self.eq(s1,inverse(s2)))
            if not self.solver.solve():return
        unique={}
        for x in cells:
            if w[x] in unique:continue
            flag=self.pool.id();unique[w[x]]=flag
            forbid=sorted({self.eq(w[x],w[y]) for y in cells if x[2-side]!=y[2-side]})
            for f in forbid:self.add(-flag,-f)
            self.add(flag,*forbid)
        # Encoded incidence between the two supplied axes.
        marks=defaultdict(list)
        third=[]
        # For (4,3,5) with two disjoint left anchors all right active
        # classes are doubles. Select disjoint right edges if possible.
        # Otherwise every pair of right edges meets, and avoiding their
        # shared vertex forces the third edge of the triangle.
        triangle_required=(side==2 and (len(A),len(B),len(C))==(4,3,5)
                           and aa[1][0]==2 and cc[1][0]==0)
        avoiding=[defaultdict(list) for _ in L]
        for i,j in combinations(range(len(L)),2):
            s=slope(i,j)
            for a,b in permutations(range(len(B)),2):
                rel=self.eq(L[i]+D[a],L[j]+D[b])
                for k in range(len(R)):
                    t=axis(inverse(R[k])+inverse(D[a])+D[b]+R[k])
                    # Right gap at r^(-1) b_a^(-1) b_b r.
                    u=unique[w[cell(i,a,k)]]
                    e=self.pool.id()
                    self.add(-e,rel);self.add(-e,u)
                    self.add(-rel,-u,e)
                    marks[s,t].append(e)
                    if (i,j)==(1,2):third.append(e)
                    for z in range(len(L)):
                        if z==i or z==j:continue
                        # Require an actual critical product with no lift at z.
                        # Each candidate can witness only its own right axis.
                        ok=self.pool.id()
                        self.add(-ok,e)
                        for d in D:
                            self.add(-ok,-self.eq(L[i]+D[a],L[z]+d))
                        avoiding[z][t].append(ok)
        if triangle_required:self.add(*third)
        for byaxis in avoiding:
            choices=[]
            for flags in byaxis.values():
                g=self.pool.id()
                self.add(-g,*flags)
                choices.append(g)
            self.add(*choices)
            for j in range(len(choices)):
                self.add(*choices[:j],*choices[j+1:])
        if not self.solver.solve(): return
        pairs=[]
        for (s,t),ml in marks.items():
            f=self.pool.id();pairs.append((s,t,f))
            self.add(-f,*ml)
            for e in ml:self.add(-e,f)
        for s in sorted({s for s,t,f in pairs}):
            # Require at least two distinct right axes with a surviving left axis other than s.
            q=[]
            for t in sorted({t for u,t,f in pairs if u!=s}):
                axes=[f for u,v,f in pairs if v==t and u!=s]
                g=self.pool.id()
                self.add(-g,*axes)
                for f in axes:self.add(g,-f)
                q.append(g)
            self.add(*q)
            for j in range(len(q)):self.add(*q[:j],*q[j+1:])

class Anchored(Search):
    # The specific pair selected by the original normalization has
    # different slopes. Selections by full support may lack that property.
    separate_axes = True

    def setup(self,args):
        self.slow=0
        self.args=args
        A,B,C,aa,cc=args
        cells=list(product(range(len(A)),range(len(B)),range(len(C))))
        w={x:reduced(A[x[0]]+B[x[1]]+C[x[2]]) for x in cells}
        for F in (A,B,C):
            for a,b in combinations(F,2):
                self.add(-self.eq(a,b))
        for F in (A,C):
            self.add(*[-self.eq(a+b,b+a) for a,b in combinations(F[1:],2)])
        for side,E,N in ((0,aa,len(C)),(2,cc,len(A))):
            for k,(a,i,b,j) in enumerate(E):
                # The prescribed surviving collision has the indicated two outer
                # labels. Exclude the opposite leaf/edge.
                p,q,t,u=E[1-k]
                for v in sorted({p,t}-{a,b}):
                    for z in B:
                        self.add(-self.eq(A[a]+B[i], A[v]+z) if side==0 else
                                 -self.eq(B[i]+C[a], z+C[v]))
                marks=[]
                for c in range(N):
                    y=(a,i,c) if side==0 else (c,i,a)
                    flag=self.pool.id()
                    marks.append(flag)
                    for x in cells:
                        if x[2-side]!=c:self.add(-flag,-self.eq(w[x],w[y]))
                self.add(*marks)
        if not self.solver.solve():return
        cover(self,A,B,C,aa,cc,cells,w)
        if not self.solver.solve():return
        D=sorted(set(w.values()))
        for x,num in Counter(w.values()).items():
            if num==1:
                self.add(*sorted({self.eq(x,y) for y in D if x!=y}))
        for a,b,c in combinations(D,3):
            self.triangle(self.eq(a,b), self.eq(b,c), self.eq(a,c))
        self.base=list(self.rel.items())
        if self.solver.solve():learn(self)


def run(size,start=0,stop=None,record=None):
    t=monotonic()
    allshapes=list(shapes(*size))
    print('sizes',size,'normalized shapes',len(allshapes),'slice',start,stop,flush=True)
    totals=[0,0,0,0]
    print('index words clauses refinements slow results elapsed_s',flush=True)
    for k,(a,b) in enumerate(allshapes):
        if k<start or stop is not None and k>=stop:continue
        v=Anchored()
        v.setup(normalize(*size,a,b))
        try:
            n=0 if not v.solver.solve() else fast_refine(v)
        except RuntimeError as err:
            print('UNRESOLVED',k,a,b,v.args,err,flush=True)
            # A refinement can have added a clause since the last solve.
            # Querying a stale CaDiCaL model here is invalid.
            raise
        if v.solver.get_status() is not False:raise ValueError("Expected UNSAT")
        v.solver.delete()
        with Solver(name='glucose4',bootstrap_with=v.cnf) as other:
            if other.solve() is not False:raise ValueError("Independent SAT check failed")
        if record is not None:
            record(k, v.pool.top, v.cnf)
        print(k,len(v.rel),len(v.cnf),n,v.slow,'UNSAT x2',round(monotonic()-t,2),flush=True)
        for j,x in enumerate((1,len(v.cnf),n,v.slow)):totals[j]+=x
    if not totals[0]:raise ValueError('Empty range')
    print('PASS',size,'cases, clauses, refinements, slow',totals,'seconds',round(monotonic()-t,2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('size',type=int,nargs=3)
    parser.add_argument('--log',help='write the progress and final result to this file')
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int)
    args=parser.parse_args()
    if args.log:
        from contextlib import redirect_stdout
        with open(args.log,'w',encoding='utf8',buffering=1) as f, redirect_stdout(f):
            run(tuple(args.size),args.start,args.stop)
    else:
        run(tuple(args.size),args.start,args.stop)

