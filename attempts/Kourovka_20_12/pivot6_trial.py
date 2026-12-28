"""DD search. On a stalled diagram try an ordered list of solvable equations."""
from six_trial import *
from check_forks import amenable_word
from functools import lru_cache
from klein6 import obstruction

@lru_cache(None)
def classify(w,gens):
    return len(gens)==2 and len(w)<=18 and amenable_word(w,set(gens))

def pivot(v,ws,ids,pos,it):
    start={ids[i]:bytes(F+x for x in ws[i]) for i in pos}
    if obstruction(list(start.values())):
        keep=list(start)
        for t in sorted(keep,key=lambda h:-len(start[h])):
            if obstruction([start[h] for h in keep if h!=t]):keep.remove(t)
        v.conflicts.append(['klein',keep])
        v.add(*(-i for i in keep))
        print('KLEIN',it,keep,flush=True)
        return True
    def find(eqs,sets,rules):
        for k,H in enumerate(sets):
            g=frozenset(abs(t-F) for w in H for t in w)
            if len(g)<=1:return [rules,k,0]
            if len(g)==2:
                for h,w in eqs.items():
                    if all(abs(t-F) in g for t in w) and classify(w,g):
                        return [rules,k,h]
        if len(rules)==3:return None
        used=set()
        for h,w in sorted(eqs.items(),key=lambda a:len(a[1])):
            if len(w)>12:break
            for a in w:
                if w.count(a)+w.count(2*F-a)!=1:continue
                u=bytes([a])
                j=w.index(a)
                z=inv(w[j+1:]+w[:j])
                if a<F:u,z=inv(u),inv(z)
                if (u,z) in used:continue
                used.add((u,z))
                def sub(g):return clean(g.replace(u,z).replace(inv(u),inv(z)))
                nxt={i:y for i,q in eqs.items() if (y:=relator(sub(q)))}
                if len(nxt)==0:continue
                r=find(nxt,[[sub(q) for q in H] for H in sets],rules+[[h,abs(a-F)]])
                if r:return r
    out=find(start,v.sets,[])
    if out:
        rules,k,h=out
        lits=[i for i,a in rules]+([h] if h else [])
        v.conflicts.append(out)
        v.add(*(-i for i in lits))
        print('PIVOT',it,out,flush=True)
        return True
    Path('.work/stall6-'+str(v.ind)+'.json').write_text(json.dumps(dict(true=[ws[j] for j in pos],base=ws[:v.basecount])))
    return False

if __name__=='__main__':
    mode=sys.argv[1]
    for i in map(int,sys.argv[3:]):
        start=monotonic()
        v,steps=make(i,mode)
        n,m=v.pool.top,len(v.cnf)
        A,B,C=evaluate(FOUR,catalogue(FOUR)[i],steps)
        v.sets=[A+B,B+C];v.ind=i;v.conflicts=[];v.basecount=len(v.rel)
        print('CASE',mode,i,n,m,flush=True)
        tri,it=r.run(v,int(sys.argv[2]),True,fallback=pivot)
        if tri is not None:
            Path('.work/'+mode+'6-'+str(i)+'.json').write_text(json.dumps([steps,n,m,v.barred,tri,v.conflicts],separators=(',',':')))
        print('OPEN' if tri is None else 'DONE',i,it,round(monotonic()-start,2),flush=True)
