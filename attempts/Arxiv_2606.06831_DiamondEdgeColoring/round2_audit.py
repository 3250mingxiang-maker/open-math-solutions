"""Independent stress tests of the Round 2 counting steps on actual graphs.

The selected edge sets need not be critical. Use actual closed conflict counts,
actual types and actual layer minima in place of hypothetical core bounds.
"""
import os
for name in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[name]="1"
import networkx as nx
from itertools import combinations
from collections import Counter
from random import Random

stats=Counter()
rng=Random(260606831)

def audit(host, selected):
    V=set(host)
    N={v:set() for v in V}
    for a,b in selected:
        N[a].add(b)
        N[b].add(a)
    d=host.degree[0]
    M=d+1
    K=d*M//2
    G={v:set(host[v]) for v in V}
    S={v:G[v]|{v} for v in V}
    assert all(len(s)==M for s in S.values())
    delta={v:d-len(N[v]) for v in V}
    mu=min(delta.values())
    H={}
    for a,b in selected:
        h=sum((bool({a,b}&{c,e}) or sum(int(x in G[y]) for x in (a,b) for y in (c,e))>=3)
              for c,e in selected)
        H[a,b]=H[b,a]=h
        assert h==sum(sum(x in S[y] for x in f for y in (a,b))>=3 for f in selected)
    def loss(a,b):
        t=len(S[a]-S[b])
        return t*(d-2*t)-2*(H[a,b]-K)
    T=max(len(S[a]-S[b]) for a,b in selected)
    for u in V:
        if delta[u]!=mu:continue
        dist={u:0}
        queue=[u]
        for v in queue:
            for z in N[v]:
                if z not in dist:
                    dist[z]=dist[v]+1
                    queue.append(z)
        C0=set(queue)
        root=N[u]|{u}
        A2={v for v in queue if dist[v]==2}
        A=root|A2
        Y3={v for v in queue if dist[v]==3}
        L=min((len(G[z]&root) for z in A2),default=0)
        Z=min((len(G[z]&root) for z in Y3),default=0)
        tau=max(len(S[v]-root) for v in root)
        B0=sum(len(S[v]-S[u]) for v in N[u])
        assert B0+mu*(mu+1)<=sum(d-len(N[w]&S[u]) for w in S[u])
        def cut(C,D):
            assert C<=root and D<=S[u]-C
            links=sum(len(G[x]&D) for x in C)
            for x in C-{u}:
                m=len(D-S[x]);t=len(S[u]-S[x])
                assert links >= (len(C)-t+m-1)*m-loss(u,x)
                assert 8*links >= 8*(len(C)-1)*m+7*m*m-2*d*m-d*d+16*(H[u,x]-K)
                stats["cut_rows"]+=1
        for z in A2-S[u]:
            C=root&G[z]
            cut(C,S[u]-C)
        for z in A2:
            for v in N[z]&N[u]:
                I=S[v]&S[u]&S[z]
                J=(S[u]&S[z])-S[v]
                D=S[v]-S[u]-S[z]
                X=(S[v]&S[u])-S[z]-{u,z}
                Y=(S[v]&S[z])-S[u]-{u,z}
                adj=int(z in G[u])
                q,j=len(I),len(J)
                m,n=sorted((len(X),len(Y)))
                R=q*j-(H[u,v]+H[v,z]-2*K)-(1-adj)*(m+n)
                c={}
                for side,end,opp in [(X,u,Y),(Y,z,X)]:
                    for x in side:
                        c[x]=delta[x]+len(N[x]&(side|D))+len(N[x]-S[v]-S[end])
                        assert len(N[x]&opp)>=len(side)-1-c[x]
                assert R>=len(D)*(d-q)
                assert 2*R>=sum(c.values()) and 2*R>=n*(n-m-1)
                for x in X:
                    for y in N[x]&Y:
                        assert len(S[x]&S[y])<=q+j+2-2*adj+c[x]+c[y]
                        stats["forced_links"]+=1
                if c:
                    r=min(c.values())
                    hh=M-T-q-j-2+2*adj
                    assert 2*R>=(m+n)*r+max(0,m-1-r)*max(0,hh-2*r)
                stats["two_paths"]+=1
                for y in N[z]&Y3:
                    path=[u,v,z,y]
                    masks={w:sum((w in S[p])<<i for i,p in enumerate(path)) for w in V}
                    left=H[u,v]+2*H[v,z]+H[z,y]
                    assert left==sum(sum(a*((masks[i]>>b&3).bit_count()+(masks[k]>>b&3).bit_count()>=3)
                        for b,a in enumerate([1,2,1])) for i,k in selected)
                    assert all((masks[w]&9)!=9 or not (u in N[w] and y in N[w]) for w in V)
                    stats["four_stars"]+=1
        for a,b in selected:
            if a not in C0:continue
            W=S[a]&S[b]
            U=S[a]|S[b]
            P=U-W
            t=len(P)//2
            i,j=len(W-C0),len(P-C0)
            s,k=len(W),i+j
            assert loss(a,b)>=2*i+j+i*max(0,M-k)+(s-i-2)*max(0,k-t)+i*(2*t-j)+(s-i-2)*j
            if a in A or b in A:
                C=W&root
                cut(C,root-U)
                r,p,w=len(C),len(P&root),len(U&root)
                i,j=len(W-A),len(P-A)
                E=int(w>=M-tau)
                O=sum(d-len(N[x]&U) for x in C)
                assert O>=r*max(0,M-tau-w,i+j-t)
                assert loss(a,b)>=O+i*max(0,w-t)+p*max(0,i-1,d-t-r-tau)+max(j*max(0,r-E),max(0,r-2*E)*max(0,2*t-p-tau))
                stats["exterior_edges"]+=1
            if dist[a]>dist[b]:a,b=b,a
            if dist[a]<3 or dist[b]!=dist[a]+1:continue
            dep=int(dist[a]>=4)
            X,Y=len(S[a]&root),len(S[b]&root)
            C=W&root
            c,p=len(C),len(P&root)
            J=W&A2
            j=len(J)
            h=len(W)-c-2-j
            B=len(P&A2)
            TC=max((len(S[v]-root) for v in C),default=0)
            o=max(0,M-TC-c-p)
            O=max(0,L-c-p,mu-1-dep)
            extra=max(0,c*(2*t-p-TC+2)+j*max(0,L-p-O))
            actualQ=sum(len((G[x]&root)-U) for x in J)
            rm=max((len(N[v]&J) for v in P&root),default=0)
            base=(max(mu,X+j*dep)+max(mu,Y+j)+c*max(mu,2+o)+j*(1+dep+O)
                  +h*mu+p*(h+1)+p*(j-rm)+extra)
            assert actualQ<=loss(a,b)-base+extra+j*O
            for v in (P&root)-{u}:
                t0=len(S[u]-S[v])
                assert loss(u,v)>=M-t0-mu+max(0,len(N[v]&J)-mu)*max(0,d-t0-mu-c-p)-actualQ
            plus=((B if dep else len(P&A2&S[b]))+h*min(B,max(0,Z-mu))
                  +max(0,c*(2*t-p-B)-extra)+c*max(0,M-c-p-j-B-max(mu,2+o)))
            assert base+plus<=loss(a,b),(d,base,plus,loss(a,b))
            stats["later_layers" if dep else "fourth_layer"]+=1
    stats["graphs"]+=1

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for n in (8,12,16,20,24,30):
        for d in range(3,min(n,14)):
            for rate in (.45,.8,1.0):
                graph=nx.random_regular_graph(d,n,seed=rng)
                edges=[(a,b) for a,b in graph.edges if rng.random()<=rate]
                if edges:audit(graph,edges)
    assert len(stats)==8 and min(stats.values())>0
    print("PASS",dict(stats))
