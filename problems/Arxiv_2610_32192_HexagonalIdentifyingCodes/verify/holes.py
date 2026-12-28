"""Local consistency for regions with a prescribed possible set of expensive sites."""
from patches import *
from collections import deque
class AC:
    def __init__(self,C,j=2):
        self.j=j
        reps,V=read_core(C,j)
        self.V=V
        self.layers=[frozenset()]*j+[frozenset(range(len(V)))]
        for r in range(j+1,20):
            if not Path(f'core{C}_{r}.txt').exists():break
            A=set(read_core(C,r)[1])
            self.layers.append(frozenset(i for i,w in enumerate(V) if w in A))
            if not A:break
        assert not self.layers[-1]
        self.left=[];self.right=[]
        for d in dirs:
            f=make_proj(translate(G,offset(d)),G)
            m=f((1<<54)-1)
            self.left.append([v&m for v in V])
            self.right.append([f(v) for v in V])
    def propagate(self,A,start):
        todo=deque(start);pending=set(start)
        while todo:
            u=todo.popleft();x,y=u
            pending.discard(u)
            if not A[u]:return False
            for j,(a,b)in enumerate(dirs):
                v=x-a,y-b
                if v not in A:continue
                left=self.left[j];right=self.right[j]
                keys={right[i]for i in A[u]}
                M=frozenset(i for i in A[v]if left[i] in keys)
                if not M:return False
                if len(M)<len(A[v]):
                    A[v]=M
                    if v not in pending:todo.append(v);pending.add(v)
        return True
    def test(self,R,H,limit=0):
        depth={p:min([R-radius(*p)]+[radius(p[0]-x,p[1]-y)-1 for x,y in H]) for p in ball(R-self.j)}
        A={p:self.layers[min(d,len(self.layers)-1)]for p,d in depth.items()if d>=self.j}
        n=0
        def visit(A,changed):
            nonlocal n
            n+=1
            if not self.propagate(A,changed):return False
            left=[(len(T),p) for p,T in A.items()if len(T)>1]
            if not left:return True
            if n>limit:return None
            _,u=min(left)
            for i in sorted(A[u]):
                B=A.copy();B[u]=frozenset([i])
                z=visit(B,[u])
                if z!=False:return z
            return False
        return visit(A,sorted(A,key=lambda p:-depth[p])),n
def inspect(C,j,R,cap=10):
    t=monotonic()
    A=AC(C,j)
    print('zero',A.test(R,[],cap),'setup',monotonic()-t,flush=True)
    allowed=[]
    for m in range(R+1):
        for b in range(m//2+1):
            p=m-b,b
            ok,n=A.test(R,[p],cap)
            if ok!=False:allowed.append(p)
            print('r',R,p,ok,n,'sec',round(monotonic()-t,3),flush=True)
    print('left',allowed)
if __name__=='__main__':inspect(*map(int,sys.argv[1:]))
