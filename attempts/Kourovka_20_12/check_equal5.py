"""Middle subgroup and the two diagonal blocks for D,T in size 444.
The 'diagonal' runs are conditional. Only 'equal' tests the whole marking.
"""
if not __debug__:raise RuntimeError('assertions required')
from check_forks import Formula,F,inv,relator,clean,extend,certify,hashfile,tagged,T,D
from table_checks import evaluate,catalogue
from itertools import product,permutations,combinations
from collections import Counter
from pathlib import Path
import argparse,json,lzma
FOUR=(4,4,4)
K=range(4)
def indices():
    s,=[t.split()[2] for t in Path('round4-audit.log').read_text().splitlines() if t.startswith('REMAINING 444 ')]
    full={j for x in s.split(',') for j in range(int(x.split('-')[0]),int(x.split('-')[-1])+1)}
    assert len(full)==24
    chosen={j for j in full if len(catalogue(FOUR)[j][1])==3}
    assert chosen=={29,30,33,35,85,88,89,94,97,99,100,102,109}
    return chosen

def boundaries():
    # The second collision on each row pair would use the two other letters.
    poss=[]
    for i in sorted(indices()):
        X,Y=catalogue(FOUR)[i]
        assert len(X)==2 and all(len(t)==2 for t in (*X,*Y))
        for extra in product(*(permutations(sorted(set('0123')-set(q))) for q in X)):
            free=[set('0123')-{a,b} for q,r in zip(X,extra) for a,b in zip(q,r)]
            if all(any(set(t)<=f for f in free) for t in Y):
                poss.append((i,*map(''.join,extra)))
    assert poss==[(85,'23','31'),(88,'23','31'),(89,'23','31'),(102,'23','13')]
    print('PASS 13 D,T markings, 52 two-chain orientations. Residual orientations',poss)

def build(i,record,diagonal):
    steps,_,_,units,_=record
    assert i in indices()
    X,Y=pair=catalogue(FOUR)[i]
    A,B,C=data=evaluate(FOUR,pair,steps)
    assert all(L[0]==b'' for L in data)
    p=Formula()
    for U in data:
        for x,y in combinations(U,2):p.emit(-p.eq(x,y))
    for U in (A,C):
        p.emit(*[-p.eq(x+y,y+x) for x,y in combinations(U[1:],2)])
    counts=Counter(clean(a+b+c) for a in A for b in B for c in C)
    for x,r in counts.items():
        if r==1:p.emit(*sorted({p.eq(x,y) for y in counts if y!=x}))
    for U,V,W,chosen in [(A,B,C,tagged(D,X)),([inv(x) for x in C],[inv(y) for y in B],[inv(z) for z in A],tagged(T,Y))]:
        for h,k in combinations(K,2):
            for j,l in permutations(K,2):p.eq(U[h]+V[j],U[k]+V[l])
        for (h,j),(k,l) in chosen:
            g=U[h]+V[j]
            p.emit(p.eq(g,U[k]+V[l]))
            for r in K:
                if r not in (h,k):
                    for v in V:p.emit(-p.eq(g,U[r]+v))
            opts=[]
            for z in W:
                other={-p.eq(g+z,x+y+t) for x,y,t in product(U,V,W) if t!=z}
                opts.append(p.yes(sorted(other)))
            p.emit(*opts)
    if diagonal:
        zones=[sorted({clean(A[i]+b+C[k]) for i in K for b in B for k in K
                       if (int(i>=2)+int(k==3))%2==r}) for r in [0,1]]
        for x,y in product(*zones):p.emit(-p.eq(x,y))
    used=set()
    for x,y,z in combinations(sorted(counts),3):
        t=tuple(sorted((p.eq(x,y),p.eq(x,z),p.eq(y,z))))
        if 1 in t or t in used:continue
        used.add(t)
        a,b,c=t
        if a==b:p.emit(-a,c)
        elif b==c:p.emit(-b,a)
        else:p.tri(a,b,c)
    return extend(p,i,record,(int(diagonal),len(counts)),B)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--stem',default='diag5')
    ap.add_argument('--collect',type=int,nargs='+')
    ap.add_argument('--full',action='store_true')
    args=ap.parse_args()
    boundaries()
    root=Path('.work')/args.stem;root.mkdir(exist_ok=True)
    b=Path(args.stem+'.xz');l=Path(args.stem+'.log')
    if args.collect:
        base='equal5' if args.full else 'diag5'
        assert len(args.collect)==len(set(args.collect))
        data={str(i):json.loads((Path('.work')/(base+'-'+str(i)+'.json')).read_bytes()) for i in args.collect}
        b.write_bytes(lzma.compress(json.dumps([not args.full,data],separators=(',',':')).encode(),preset=4))
    conditional,data=json.loads(lzma.decompress(b.read_bytes()))
    assert conditional==(not args.full) and data
    assert set(map(int,data))<=indices()
    lines=[]
    for i,r in data.items():
        s=certify(int(i),json.dumps(r,separators=(',',':')).encode(),conditional,root,build)
        lines.append(s);print(s,flush=True)
    raw='\n'.join(lines)+'\n'
    if args.collect:l.write_bytes(raw.encode())
    else:assert l.read_text()==raw
    print('PASS',b,hashfile(b),'diagonal only' if conditional else 'full markings',len(lines),sum(int(x.split()[10]) for x in lines))
if __name__=='__main__':main()
