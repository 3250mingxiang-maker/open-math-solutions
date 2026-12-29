from itertools import product
from verify_bounds import edge_types, budget, component_tests, third_layer, fourth_layer, volume

def path_ok(d,mu,a,b,l,j,T,g=0,adj=False):
    M=d+1
    q=M-a-b+l
    c=q+j
    x,y=b-l,a-l
    if adj:
        if mu==0 or q<3: return False
        t=0
    else:
        if min(x,y)<1: return False
        t=1
    # disjoint costs of u,z and L
    base=2*(g+1) + (x+y-2 if t else 0) + l*(d-q)
    rem=q*j-base
    if rem<0 or q*j<2*(g+1)+M*mu: return False
    # X, Y exclude u and z
    m,n=sorted((x-t,y-t))
    H=M-T-c-2+(0 if t else 2)
    C=2*rem
    if C<(n-m-1)*n: return False
    if H<=0: return True
    # total intersection cost 
    if not any((m+n)*i+max(m-1-i,0)*max(H-2*i,0)<=C for i in range(H//2+2)):return False
    return True
def table(d,mu,ts,g=0):
    M=d+1; T=max(ts)
    rows={}
    for a,b in product(ts,repeat=2):
        for l in range(min(a,b)+int(mu>0)):
            q=M-a-b+l
            for j in range(1,min(a,b)+1):
                for adj in (False,True):
                    if not path_ok(d,mu,a,b,l,j,T,g,adj):continue
                    for X in range(max(0,q+j-mu),min(q+j-int(adj),M-mu)+1):
                        rows.setdefault(X,[]).append((a,b,l,q,j))
    return rows
if __name__=='__main__':
 for d in [*range(16,36),40,50,60,70]:
    print('d',d,'outside',max([0]+[i*(i-1)//2+i*j for a,i,j,*_ in component_tests(d,edge_types(d,0))]))
    for mu in range(min(4,d)):
        ts=edge_types(d,mu)
        if not ts: continue
        rows=table(d,mu,ts)
        try: l3=third_layer(d,mu,ts,rows)
        except AssertionError as ex: l3=['fail',len(ex.args[0][-1]) if ex.args else 0]
        l4=next(fourth_layer(d,mu,ts,rows),None)
        print('mu',mu,'T',max(ts),'L',min(rows),rows[min(rows)][:1],'l3',l3,'l4',l4,'spare',2*d*(d+1)-max(volume(d,mu,ts,rows)))
