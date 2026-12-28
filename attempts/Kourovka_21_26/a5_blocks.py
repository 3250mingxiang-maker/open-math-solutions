"""Optimal stabilizer orders on small binary blocks in the 15-coset problem."""
if not __debug__:
    raise RuntimeError("assertions required")

from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import json

from a5_degree import P, identity, cosets, subgroup_masks


def elements(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask^=b


def layer():
    action,labels=cosets()
    factors=sorted(P)
    assert factors[0]==identity
    ops=[]
    for flip,x,y in product(range(2),factors,factors):
        ops.append((flip,1-flip)+tuple(2+15*flip+a for a in action[x])+
                   tuple(17-15*flip+b for b in action[y]))
    # Bit sets for the transporters between actual ordered coset pairs.
    transport={}
    for i,j in product(range(15),repeat=2):
        name=''.join(sorted([labels[i],labels[j]]))
        row=transport.setdefault(name,{}).setdefault((i,j),{})
        for k,g in enumerate(ops):
            a,b=sorted([g[i+2],g[j+17]])
            v=(a-2,b-17)
            row[v]=row.get(v,0)+(1<<k)
    assert sum(map(len,transport.values()))==225
    stab={s:{w:r[w] for w,r in d.items()} for s,d in transport.items()}
    sub=list(subgroup_masks(ops))
    assert len(sub)==len(set(sub))==576
    score={h:{s:min((h&b).bit_count() for b in r.values())
              for s,r in stab.items()} for h in sub}
    inds={g:i for i,g in enumerate(ops)}
    mult=[[inds[tuple(y[i] for i in x)] for y in ops] for x in ops]
    inv=[r.index(0) for r in mult]
    return sub,transport,stab,score,mult,inv


def join(x,y):
    return min(x,y)+max(x,y)


def tableaux(score):
    # An allowed replacement works for every subgroup. The choice of the
    # actual two cosets can depend on the subgroup and the original word.
    ts=sorted(next(iter(score.values())))
    a={s:{t for t in ts if 'U' not in t and all(r[t]<=r[s] for r in score.values())}
       for s in ts}
    levels=[]
    for h in (1,2,3):
        levels.append(a)
        if h==3:
            break
        a={x+y:({x+y} if 'U' not in x+y else set()) |
               {join(s,t) for s,t in product(a[x],a[y]) if s!=t}
           for x,y in combinations_with_replacement(sorted(a),2)}
    b=levels[1]
    hard=sorted([w,sorted(choices)] for w,choices in b.items()
                if 'U' in w and len(choices)<3)
    assert hard==[['AAAU',['AAAB','AAAC']],['ABAU',['AAAB','ABAC']]]
    clean={w:set(t for t in choices if t.count("C")<=1)
           for w,choices in levels[2].items() if 'U' not in w}
    assert len(clean)==231 and all(clean.values())
    narrow=sorted([w,*choices] for w,choices in clean.items()
                  if w.count("C")>=2 and len(choices)==1)
    assert narrow==[['AAACAAAC','AAABAAAC'],['ABACABAC','AAABABAC']]
    return dict(pair=[[w,sorted(v)] for w,v in sorted(levels[0].items())],
                hard=hard,narrow=narrow,
                few=sorted([w,len(choices),min(t.count('C') for t in choices)]
                           for w,choices in clean.items()))


def projections(sub,transport,stab,score,mult,inv):
    # N is the projection after fixing the second pair, D the kernel of
    # the action on that pair, M the full projection before fixing it.
    def normalizer(d):
        return sum(1<<i for i in range(128)
                   if all(d>>mult[mult[i][j]][inv[i]] & 1 for j in elements(d)))

    def abelian(m,d):
        return all(d>>mult[mult[i][j]][inv[mult[j][i]]] & 1
                   for i,j in product(elements(m),repeat=2))

    rare=[]
    for n in sub:
        s=score[n]
        if s["AU"]<min(s[t] for t in ("BB","BC","CC")):
            assert s["AU"]==s["AA"]==s["AB"]==s["AC"]==1
            rare.append(n)
    assert len(rare)==18
    report=Counter()
    stages=[]
    for r in ("AA","AB"):
        counts=[0]*5
        for n in rare:
            keep=[w for w,b in stab[r].items() if n&b==1]
            sizes=sorted({(n&b).bit_count() for b in stab["AU"].values()})
            assert sizes[0]==1 and keep
            s=stab[r][keep[0]]
            for d in sub:
                if n&d!=d or 2*d.bit_count()<n.bit_count():
                    continue
                counts[0]+=1
                norm=normalizer(d)
                for m in sub:
                    if n&m!=n or m&norm!=m:
                        continue
                    counts[1]+=1
                    if not all(m&transport[r][keep[0]][w] for w in keep):
                        continue
                    counts[2]+=1
                    if (m&s).bit_count()*d.bit_count()!=n.bit_count():
                        continue
                    counts[3]+=1
                    if d==n and not abelian(m,d):
                        continue
                    counts[4]+=1
                    types={"AA","AB","AC","BB","BC","CC"}
                    have={join(r,k) for k in ("AA","AB","AC") if k!=r}
                    for p,q in product(types,repeat=2):
                        if p!=q and score[m][p]==score[d][q]==1:
                            have.add(join(p,q))
                    assert len(have)>=3
                    report[r,n.bit_count(),len(keep),d.bit_count(),m.bit_count(),
                           tuple(sorted(have))]+=1
        stages.append([r,*counts])
    return dict(rare=sorted([v,n] for v,n in Counter(
                     x.bit_count() for x in rare).items()),stages=stages,
                swap=[[r,n,k,d,m,list(l),t] for (r,n,k,d,m,l),t in sorted(report.items())])


def main():
    a=layer()
    result=tableaux(a[3]) | projections(*a)
    for key in ('hard','narrow','rare','stages','swap'):
        print(key,result[key])
    Path("a5_blocks.json").write_text(json.dumps(result,separators=(",",":")).replace(
        "],[","],\n[")+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
