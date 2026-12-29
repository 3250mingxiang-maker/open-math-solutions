"""Stress-test the local counting lemmas away from the critical threshold.

Every graph here is regular. F is an arbitrary subset of its edges. In place
of the critical lower bounds we use the actual closed conflict degrees.
This complements, and does not replace, the proof and verify_bounds.py.
"""
import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
from collections import Counter
from itertools import combinations
from random import Random
import networkx as nx


def audit(g, F, counts):
    d = g.degree[0]
    M = d+1
    K = d*M//2
    V = set(g)
    S = {v:set(g[v])|{v} for v in g}
    assert all(len(s)==M for s in S.values())
    N = {v:set() for v in V}
    for x,y in F:
        N[x].add(y)
        N[y].add(x)
    delta = {v:d-len(N[v]) for v in V}
    mu = min(delta.values())
    if not F:
        return
    def internal(A):
        return sum(len(A & N[x]) for x in A)//2
    def cross(A,B):
        return sum(len(B & N[x]) for x in A)
    H = {e:1 for e in F}
    for e,f in combinations(F,2):
        if set(e)&set(f) or sum(g.has_edge(x,y) for x in e for y in f)>=3:
            H[e]+=1
            H[f]+=1
    def size(x,y):
        return H[min(x,y),max(x,y)]
    T = max(len(S[x]-S[y]) for x,y in F)
    for x,y in F:
        W,U,P = S[x]&S[y],S[x]|S[y],S[x]^S[y]
        t = len(P)//2
        defect = sum(delta[w] for w in W)+cross(W,V-U)
        misses = (len(W)-1)*2*t-cross(W,P)
        assert size(x,y) == internal(W)+cross(W,P)
        assert t*(d-2*t)-2*(size(x,y)-K) == defect+misses >= 2*(delta[x]+delta[y])
        counts["closed_neighborhoods"] += 1
    for u in sorted(V):
        if delta[u]!=mu:
            continue
        root = N[u]|{u}
        layers = [set([u]),N[u]]
        reached = set(root)
        for length in (2,3,4):
            new = set().union(*(N[v] for v in layers[-1])) - reached
            layers.append(new)
            reached |= new
        if not layers[2]:
            continue
        L = min(len(S[z]&root) for z in layers[2])
        # For every pair of consecutive F-edges, test the exact boundary
        # overlap identity and the two stronger lower bounds.
        for z in layers[2]:
            for v in N[u]&N[z]:
                A,B = S[v]-S[u],S[v]-S[z]
                I,D = S[u]&S[v]&S[z], (S[u]&S[z])-S[v]
                q,j,l = len(I),len(D),len(A&B)
                a,b = len(A),len(B)
                extra = size(u,v)+size(v,z)-2*K
                unused = sum(1 for x in S[v] for y in N[x]-S[v]
                             if not ((x in S[u] and y in S[u]) or (x in S[z] and y in S[z])))
                assert cross(I,D) == extra+sum(delta[x] for x in S[v])+internal(A)+internal(B)+unused
                counts["two_step_identities"] += 1
                if mu==0:
                    missing = len((S[z]&root)-N[z])
                    assert q*j >= extra-2+a+b-2*l+missing
                    for y in layers[3]&S[v]:
                        assert q*j >= extra-2+d+a-2*l
                        counts["designated_intermediaries"] += 1
        for layer in (3,4):
            for y in layers[layer]:
                Y = len(S[y]&root)
                for z in N[y]&layers[layer-1]:
                    X = len(S[z]&root)
                    W,P = S[z]&S[y],S[z]^S[y]
                    c,p = len(root&W),len(root&P)
                    r,t = len(W)-c-2,len(P)//2
                    C = root&W
                    R = W-C-{y,z}
                    assert len(R)==r
                    if layer==3:
                        if mu>1:
                            continue
                        h=int(u in P)
                        T0=max((len(S[u]-S[x]) for x in C), default=0)
                        out=max(0,M-mu-T0-p-c)
                        good=R&layers[2]&N[y]
                        i=len(good)
                        j=len((R&layers[2])-N[y])
                        k=r-i-j
                        other=layers[2]&N[y]
                        cmin=min(len(S[w]&S[y]&root) for w in other)
                        wmin=min(delta[w] for w in other)
                        private=p*max(0,len(W)-c-1-T-mu)
                        lb=(mu+max(mu,Y+j)+c*(1+out)+i*wmin+j+k*mu
                            +max(private,Y-c+k*p+(i+j)*h)
                            +max(0,c*(2*t-p-T0-mu+2)+i*max(0,c+cmin-Y)))
                    else:
                        out=max(0,M-mu-T-p-c)
                        j=len(R&layers[2])
                        lb=(max(mu,X)+max(mu,Y+j)+p+c*max(mu,2+out)
                            +(r-j)*(mu+p)+j*max(mu,1+max(0,L-p-c))
                            +max(0,c*(2*t-p-T-mu+2)))
                    actual=t*(d-2*t)-2*(size(z,y)-K)
                    assert actual>=lb, (d,mu,z,y,X,Y,c,p,lb,actual)
                    counts[f"layer_{layer}_inequalities"] += 1
        for v in N[u]:
            w = len(S[u]&S[v])
            a = M-w
            actual = a*(d-2*a)-2*(size(u,v)-K)
            hits = len((layers[3]-S[u])&S[v])
            assert actual >= hits*(w-mu)
            if hits:
                assert actual >= (w-1)*mu + w-mu
            B0 = sum(len(S[vv]-S[u]) for vv in root)
            assert B0 <= 2*(K-internal(S[u]))
            assert K-internal(S[u]) <= a*(d-a)-(size(u,v)-K)-hits*(d-a-mu)
            counts["third_layer_charges"] += 1
    counts["graphs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    rng = Random(260606831)
    stats = Counter()
    for n in (8,12,16,20,24,30):
        for d in range(2,min(n,16)):
            for repetition in range(5):
                g = nx.random_regular_graph(d,n,seed=rng)
                keep = (1,.95,.85,.7,.5)[repetition]
                F = sorted((min(x,y),max(x,y)) for x,y in g.edges if rng.random()<keep)
                audit(g,F,stats)
    assert set(stats)=={"graphs","closed_neighborhoods","two_step_identities",
                        "designated_intermediaries","layer_3_inequalities",
                        "layer_4_inequalities","third_layer_charges"}
    assert min(stats.values())>0
    print("PASS",dict(stats))
