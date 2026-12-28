"""Discovery of short odd-path examples. See check_five_words.py for all
33 path certificates, including the even words and longer examples."""
from audit_five import parse
from itertools import product, permutations
from pathlib import Path
import json
if not __debug__:raise RuntimeError('assertions required')
I=range(3)
def test(es,W):
    # Build the paths. Zero denotes the common source.
    cells={cell:k for k,e in enumerate(es) for cell in e}
    ports=list(map(dict,es))
    ar=[[]]
    ends=[]
    for w in W:
        x=0
        for i in range(1,len(w),2):
            y=len(ar)
            ar.append([(w[i],[(x,w[i-1])])])
            ar[x].append((w[i-1],[(y,w[i])]))
            x=y
        ends.append((x,w[-1]))
    for i,(x,s) in enumerate(ends):
        ar[x].append((s,[ends[j] for j in I if i!=j]))
    alive={(x,e) for x in range(len(ar)) for e in range(len(es))}
    ranks=[]
    while alive:
        lost=[]
        for x,e in alive:
            check=0
            for s,adj in ar[x]:
                if s not in ports[e] or any((y,cells.get((t,ports[e][s]))) in alive for y,t in adj):
                    check+=1
            if check<2:lost.append((x,e))
        if not lost:return None
        alive.difference_update(lost)
        ranks.append(len(lost))
    return ranks

def combos(length):
    for w in product(I,repeat=length):
        if all(x!=y for x,y in zip(w,w[1:])):yield w
def run():
    data=json.loads(Path('five-grids.json').read_bytes())
    remain={k:parse(s) for k,(s,tag,*_) in enumerate(data) if tag in ('cycle','forest')}
    for lim in (3,5):
        opts=[w for n in range(1,lim+1,2) for w in combos(n)]
        words=sorted((W for W in product(*[[w for w in opts if w[0]==i] for i in I])
                      if len({w[-1] for w in W})==3 and max(map(len,W))==lim),
                     key=lambda W:sum(map(len,W)))
        for k,es in list(remain.items()):
            for W in words:
                ranks=test(es,W)
                if ranks:
                    print(k,*[''.join(map(str,w)) for w in W],*ranks,flush=True)
                    del remain[k]
                    break
        print('Remaining',lim,len(remain),*remain,flush=True)
if __name__=='__main__':run()
