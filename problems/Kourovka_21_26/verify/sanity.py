"""Round 2, independent exhaustive checks. Python standard library only."""
from collections import Counter, defaultdict
from csv import DictReader
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import json, math, sys
if not __debug__:
    raise RuntimeError("run with assertions enabled")
home = Path(__file__).resolve().parent
base = Path(sys.argv[1]) if len(sys.argv)>1 else home/'patched'
def read(name):
    return json.loads((base/name).read_text(encoding='utf8'))

# Use integers as 60-bit sets. Generate Sylows as the conjugates of three seeds.
e = tuple(range(5))
def mul(a,b): return tuple(a[i] for i in b)
def inv(a): return tuple(a.index(i) for i in e)
S = list(permutations(e))
A = [a for a in S if sum(x>y for i,x in enumerate(a) for y in a[i+1:])%2==0]
def close(*gens):
    seen={e}
    while True:
        nxt=seen|{mul(x,y) for x in seen for y in gens}
        if nxt==seen: return seen
        seen=nxt
U=close((1,0,3,2,4),(2,3,0,1,4))
P=close(*U,(1,0,2,3,4))
cosets={frozenset(mul(g,h) for h in P) for g in A}
assert sorted(sum(mul(x,next(iter(C))) in C for x in P) for C in cosets)==[1]*8+[2]*4+[4]*2+[8]
assert Counter(sum(mul(x,next(iter(C))) in C for x in U) for C in cosets)=={1:12,4:3}
def blocks(H):
    fam={frozenset(mul(mul(g,h),inv(g)) for h in H) for g in S}
    result=[]
    for L,R in product(fam, repeat=2):
        todo=set(A); good=[]
        while todo:
            t=todo.pop()
            cell={mul(mul(l,t),r) for l in L for r in R}
            todo-=cell
            if len(cell)==len(H)**2: good.append(sum(1<<A.index(x) for x in cell))
        result.append((sum(good),good))
    return result
two,three,five=map(blocks,(U,close((1,2,0,3,4)),close((1,2,3,4,0))))
X=[x for _,cells in two for x in cells]
counts=[sum(len(t) for _,t in family) for family in (two,three,five)]
assert counts==[75,600,72]
def triples():
    for x,(a,D),(b,E) in product(X,three,five):
        z=x&a&b
        yield z.bit_count(),sum(bool(z&t) for t in D),sum(bool(z&t) for t in E)
mins=tuple(map(min,zip(*triples())))
assert mins==(8,4,2)
print('S5 acting on A5/U; A5 ordered regular cells',counts,'joint minima',mins)
data=read('psl2_cells.json')
for p,fam in [('3',three),('5',five)]:
    hist=Counter(tuple(sorted(((x&t).bit_count() for t in D),reverse=True)) for x in X for _,D in fam)
    for q in ['4','5']:
        assert hist=={tuple(k):v for k,v in data['profiles'][q][p]['profiles']},'cell profile'

# GL_8(5) at 3: four nonzero F25 coordinates, first triple not monochrome mod C3.
good=(24**3-8*3**3)*24
margin=F(14,25)**3-(1-F(good,5**8))
rows=read('final_bounds.json')
assert margin==F(4567,390625)==F(rows['minimum_numeric_margin']),'claimed margin'
assert min(F(r[-2])-F(r[-1]) for r in rows['cases'] if r[-1]!=None)==margin
assert {r[2] for r in rows['cases'] if r[:2]==[5,8] and r[-1] and F(r[-2])-F(r[-1])==margin}=={288,864,1440,1568}
print('r=5, d=8, 3-regular vectors',good,'margin',margin)

# Signed automorphisms of two unordered pairs, tested as literal subgroups.
W=[(a,s) for a in permutations(range(4)) if a[0]//2==a[1]//2 for s in product([1,-1],repeat=4)]
stab=Counter(frozenset(i for i,(a,s) in enumerate(W) if all((v[j]-s[j]*v[a[j]])%3==0 for j in range(4)))
             for v in product(range(3),repeat=4))
minimal=[x for x in stab if not any(y<x for y in stab)]
assert len(W)==128 and len(frozenset.intersection(*stab))==1
assert Counter(map(len,minimal))=={4:8,8:16}
assert Counter(len(x) for x in minimal for _ in range(stab[x]))=={4:32,8:32}
assert read('wreath.json')['quotient']['distinct_minima']=={str(n):k for n,k in Counter(map(len,minimal)).items()},'inclusion minima'
print('F3^4 distinct inclusion minima by order',dict(Counter(map(len,minimal))))

# Independent reference profiles. At 2 in J1 use the single involution class,
# |C(t)|=120. At odd primes count generators of cyclic Sylows.
ref=home.parent/'Kourovka_21_2'/'tables.json'
profiles=json.loads(ref.read_text(encoding='utf8'))['profiles'] if ref.exists() else {}
j=profiles.get('J1',{'2':1463,'3':5852,'5':11704,'7':25080,'11':15960,'19':27720})
small=set('J_1 J_2 J_3 HS M11 M12 M22 M23 M24'.split())
large=set("B Co1 Co2 Co3 Fi22 Fi23 Fi24' He HN J4 Ly M McL ON Ru Suz Th".split())
groups=defaultdict(dict); nrows=0
for filename in ['simple_cases.tsv','sporadic.tsv']:
    with (base/filename).open(encoding='utf8',newline='') as f:
        for row in DictReader(f,delimiter='\t'):
            g=row.get('socle',row.get('group'))
            if filename=='simple_cases.tsv' and g not in small: continue
            n,a,p,k=(int(row[l]) for l in ('order','outer','prime','P'))
            if 'H' in row:
                assert int(row['H'])==n*(a if p==2 else 1)
                loss=F(int(row['bad']),int(row['H']))
            else:
                nrows+=1
                loss=F(int(row['bad_numerator']),int(row['bad_denominator']))
            assert 0<=loss<1 and p not in groups[g] and a in (1,2)
            assert p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))
            u=n*a; part=1
            while u%p==0: part*=p; u//=p
            assert k==part>1,'Sylow order'
            if g=='J_1':
                bound=49*120 if p==2 else F(175560*(p-1),j[str(p)])
                assert n==175560 and 175560==120*j['2'] and n*loss==bound,'J1 bound'
            groups[g][p]=(k,loss,n,a)
assert set(groups)==small|large and nrows==128
margins={}
for g,T in groups.items():
    d,b,n,a=T[2]
    assert all(t[2:]==(n,a) for t in T.values()) and math.prod(t[0] for t in T.values())==n*a
    label='F3+' if g=="Fi24'" else g.replace('_','')
    if profiles: assert sum(profiles[label].values())==n,(label,n)
    D=F(d*d,a); w=max(T[p][0] for p in T if p!=2)
    o=sum(T[p][1] for p in T if p!=2)
    if g in ('M12','M22'):
        gap=(n*(1-b)-2*D)*(1-4*w*w/D)-n*o
        assert D>4*w*w and gap==dict(M12=16365,M22=95604)[g]
    else: gap=n*(1-b-o)-6*max(D,w*w)
    assert gap>0,'sporadic inequality'
    margins[g]=gap
print('sporadics',len(groups),'reference orders checked',len(groups) if profiles else 0,
      'J1 margin',margins['J_1'],'M12/M22',margins['M12'],margins['M22'])
