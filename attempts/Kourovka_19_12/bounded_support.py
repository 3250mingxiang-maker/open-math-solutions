"""An exhaustive down-set check for target supports just above n/5.
For each fixed-point-free even target mu, rule out all source types t
that admit a loop on some submultiset, or a nonsplit merge. See solution.md.
"""
from class_math import parts, transpose, characters, P, np, split
from explore import representative, label, conjugate
from collections import Counter
import argparse, json, random
from pathlib import Path
from time import perf_counter

def missing(n,targets,prime=P):
    """One mask per partition t, with bit i cleared when mu_i has a certified
    S_n type loop at t. Only nonzero modular residues certify loops."""
    cols=parts(n)
    trg=[u+(1,)*(n-sum(u)) for u in targets if sum(u)<=n]
    active=len(trg)
    if not active:
        return [(1<<len(targets))-1]*len(cols)
    idx={t:i for i,t in enumerate(cols)}
    rows=[r for r in cols if r>=transpose(r)]
    A=characters(n,rows,cols,prime)
    factors=[pow(int(z),-1,prime)*(1 if r==transpose(r) else 2) for z,r in zip(A[:,-1],rows)]
    assert len(rows)*(prime-1)**2 < 2**53
    B=(A**2*np.asarray(factors)[:,None]%prime).astype(np.float64)
    V=(A[:,[idx[t] for t in trg]].astype(np.float64).T @ B).astype(np.int64)%prime
    # Little-endian binary masks, one per column
    proof=np.packbits((V!=0).T,axis=1,bitorder='little')
    allbits=(1<<len(targets))-1
    return [allbits^int.from_bytes(row.tobytes(),'little') for row in proof]

def outstanding(M,K,save,tries):
    targets=[u for m in range(3,M+1) for u in parts(m)
             if (m-len(u))%2==0 and 1 not in u and len(u)>1 and u[0]>2]
    assert targets and K>=max(4,M) and M<=36
    targetbits={u:1<<j for j,u in enumerate(targets)}
    sizes=[sum(u) for u in targets]
    gt=[sum(1<<i for i,m in enumerate(sizes) if m>j) for j in range(M+1)]
    def mask(j): return gt[max(0,min(M,j))]
    # Any nonempty subset of a potential exception must also survive,
    # even if that subset has odd parity.
    layers=[{():gt[0]}]
    stats=[]
    samples={}
    outstanding_by_m=[0]*(M+1)
    extras=[0]*(M+1)
    rng=random.Random(1912)
    forbidden=[[Counter(j*x for x in u) for j in (1,2,3)] for u in targets]
    start=perf_counter()
    print("Target types",len(targets),"max support",M,"character cutoff",K,flush=True)
    for n in range(1,5*M):
        D={}
        def candidate(t,v):
            a=t[0]
            f=t.count(1)
            b=t.count(2)
            r=t.count(3)
            # A target packs into its own parts. Its superpartitions are
            # automatically removed via the parent tests.
            v &= ~targetbits.get(t,0)
            # A single cycle of length >= m can take the entire target.
            # Merges using ones, twos or threes are always nonsplit under
            # the next conservative multiplicity tests.
            v &= mask(max(a, f-2, b, r-2, n//5))
            if not v: return
            for j,d in enumerate(t):
                if j and t[j-1]==d: continue
                v &= layers[n-d].get(t[:j]+t[j+1:],0)
                if not v: return
            # W+3r >= 2m and W>2(m-4(f+b+1)) => loop.
            W=n-f-2*b-3*r
            v &= mask(min((W+3*r)//2,(W-1)//2+4*(f+b+1)))
            if v: D[t]=v
        if n<=K:
            for t,v in zip(parts(n),missing(n,targets)):
                if v: candidate(t,v)
        else:
            for a in range(1,M):
                for p,v in layers[n-a].items():
                    if not p or p[0]<=a:
                        candidate((a,)+p,v)
        layers.append(D)
        num=0
        used=[set() for _ in targets]
        reps=[representative((u+(1,)*(n-sum(u)),0)) if sum(u)<=n else None for u in targets]
        def assign(t,j,bit):
            # A split input needs two distinct nonsplit partners. Odd
            # conjugation gives either input half for each such partner.
            # Reserve all possible universal merge outputs.
            need=2 if split(t) else 1
            m=sizes[j]
            assert m<=n-2 and n<5*m
            counts=Counter(t)
            assert not any(r<=counts for r in forbidden[j])
            x=representative((t,0))
            z=list(range(n))
            for _ in range(tries):
                rng.shuffle(z)
                c=conjugate(reps[j],z)
                y,s=label(tuple(x[i] for i in c))
                if s or y in used[j] or D.get(y,0)&bit: continue
                if max(y.count(1)-2,y.count(2),y.count(3)-2)>=m:
                    continue
                mult=Counter(y)
                if any(r<=mult for r in forbidden[j]): continue
                # No merge or sparse cutoff could remove y or any subpartition,
                # so its missing bit rigorously certifies a type loop.
                used[j].add(y)
                need-=1
                if not need: return True
            return False
        for t,v in D.items():
            if (n-len(t))%2: continue
            num+=v.bit_count()
            if n>=38:
                while v:
                    bit=v&-v
                    j=bit.bit_length()-1
                    m=sizes[j]
                    if tries and assign(t,j,bit):
                        extras[m]+=1+int(split(t))
                    else:
                        outstanding_by_m[m]+=1
                        if m not in samples: samples[m]=(n,t,targets[j])
                    v-=bit
        stats.append(dict(n=n,source_types=len(D),even_pairs=num))
        if D or n<=38: print(n,len(D),num,round(perf_counter()-start,2),flush=True)
    info=dict(max_support=M,cutoff=K,targets=len(targets),layers=stats,
              attempts_per_pair=tries,extra_swaps=extras,
              unresolved_from_38=outstanding_by_m,first_examples=samples)
    print('Additional swaps:',extras)
    print('Unresolved from degree 38:',outstanding_by_m)
    for m,s in sorted(samples.items()): print(m,s)
    if save: save.write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
    return info

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    p=argparse.ArgumentParser()
    p.add_argument('--support',type=int,default=18)
    p.add_argument('--cutoff',type=int,default=23)
    p.add_argument('--out',type=Path)
    p.add_argument('--tries',type=int,default=100)
    args=p.parse_args()
    outstanding(args.support,args.cutoff,args.out,args.tries)
