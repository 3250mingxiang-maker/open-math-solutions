"""Reconcile the mathematical row inventory with two pinned GAP sources.

No GAP installation, network or search for examples is needed. The GAP reader
projects the dispatch code to lists of constructor descriptors, retaining field
tests, loops, class splitting and C9 SetSize calls. It does not construct matrix
groups or prove that the classification or the software is correct.
"""
import argparse
import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
import json
from math import factorial, gcd, prod
from pathlib import Path
import re
import tarfile
import zipfile

if not __debug__:
    raise RuntimeError("Use Python without -O")
ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'sources'
CM_HASH = '60d5c2d91a32e99ba2da398f288b1b97cf107f57f1cde6d3ce5989244b20f5a1'
CT_HASH = 'f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434'
TITS = "2F4(2)'"

def read_cm(path):
    if path.is_dir():
        files = {p.relative_to(path).as_posix():p.read_bytes() for p in path.rglob('*') if p.is_file()}
    else:
        with zipfile.ZipFile(path) as z:
            assert len(z.namelist()) == len(set(z.namelist()))
            files = {name:z.read(name) for name in z.namelist()}
    h = sha256()
    for k,v in sorted(files.items()):
        h.update(k.encode()+b'\0'+sha256(v).digest())
    if h.hexdigest()!=CM_HASH:
        raise ValueError("Unreviewed ClassicalMaximals source tree: "+h.hexdigest())
    assert b'Version := "1.4"' in files['PackageInfo.g']
    print('ClassicalMaximals 1.4',len(files),'files, tree',h.hexdigest())
    return {k:v.decode('utf8') for k,v in files.items() if k.endswith(('.gi','.gd','.tst','.xml'))}

def read_tables(path):
    if sha256(path.read_bytes()).hexdigest()!=CT_HASH:
        raise ValueError('Unreviewed CTblLib archive')
    print('CTblLib 1.3.11 archive',CT_HASH)
    prefix='ctbllib-1.3.11/'
    mot, fusion = {}, {}
    with tarfile.open(path,'r:gz') as f:
        assert b'[ "2025-05-25", "1.3.11" ]' in f.extractfile(prefix+'PackageInfo.g').read()
        data=json.load(f.extractfile(prefix+'data/attr_maxes.json'))
        assert data['attrid']=='Maxes'
        groups=[TITS,'G2(3)','G2(4)','G2(5)']
        rows={}
        for h in groups:
            rows[h],=[v for tag in ['automatic','nonautomatic'] for k,v in data[tag] if k==h]
        wanted=set(groups+sum(rows.values(),[])+['A5','4^3.L3(2)'])
        for t in f.getmembers():
            if not t.name.startswith(prefix+'data/cto') or not t.name.endswith('.tbl'):continue
            s=f.extractfile(t).read().decode('latin1')
            for m in re.finditer(r'^MOT\("([^"]+)",',s,re.M):
                name=m[1]
                if name not in wanted:continue
                assert name not in mot
                # Skip the textual description, which can contain brackets.
                head=re.match(r'\s*\[(?:\s|,|"(?:[^"\\]|\\.)*")*\],\s*',s[m.end():m.end()+8000])
                assert head,name
                i=m.end()+head.end()
                mot[name]=(t.name.split('/')[-1],s[i:i+1200])
            for m in re.finditer(r'^ALF\("([^"]+)","([^"]+)",\s*(\[[\d,\s]+\])',s,re.M):
                if m[2]==TITS and m[1] in rows[TITS]:
                    assert m[1] not in fusion
                    fusion[m[1]]=json.loads(m[3])
    assert set(mot)==wanted, wanted-set(mot)
    def centralizers(key):
        body=mot[key][1]
        if body[0]=='[':return json.loads(body.split(']',1)[0]+']')
        alias=re.match(r'0,\s*0,\s*0,\s*0,\s*\["ConstructPermuted",\["([^"]+)"\]\]\);',body)
        if alias:return centralizers(alias[1])
        if key=='A5xA5':
            assert '["ConstructDirectProduct",[["A5"],["A5"]]]' in body
            return [centralizers('A5')[0]**2]
        assert key=='2^3.L3(2)' and '["ConstructFactor",["4^3.L3(2)"],[1,2]]' in body
        c=centralizers('4^3.L3(2)')
        kernel=1+c[0]//c[1]
        assert kernel==8
        return [c[0]//kernel]
    assert rows[TITS]==['L3(3).2',TITS+'M2','2.2^8.f20','L2(25)','2^2.2^8:s3',
                        'A6.2^2',TITS+'M7','5^2:4A4']
    assert '["ConstructPermuted",["L3(3).2"]]' in mot[TITS+'M2'][1]
    assert '["ConstructPermuted",["A6.2^2"]]' in mot[TITS+'M7'][1]
    tc=centralizers(TITS)
    assert len(tc)==22 and tc[0]==17971200
    orders={}
    for h in groups:
        orders[h]=[centralizers(k)[0] for k in rows[h]]
        assert all(centralizers(h)[0]%a==0 for a in orders[h])
        print(h,centralizers(h)[0],mot[h][0],list(zip(rows[h],orders[h])))
    assert len(fusion)==8
    for key,f in fusion.items():
        c=centralizers(key)
        assert len(f)==len(c) and f[0]==1
        assert all(1<=j<=len(tc) and tc[j-1]%x==0 for j,x in zip(f,c))
    for i in (0,5):
        a,b=rows[TITS][i:i+2]
        assert fusion[a]!=fusion[b] and centralizers(a)==centralizers(b)
    # Extract the actual literal expression for M in the two executable proofs.
    # Only arithmetic and literal list construction are evaluated below.
    def ledger(filename,fn,assignments,env):
        tree=ast.parse((ROOT/filename).read_text('utf8'))
        fun,=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name==fn]
        for x in fun.body:
            if isinstance(x,ast.Assign) and x.targets[0].id in assignments:
                assert all(isinstance(a,(ast.List,ast.Dict,ast.Tuple,ast.Constant,ast.Name,
                    ast.Load,ast.BinOp,ast.Mult,ast.Add,ast.Sub,ast.Pow,ast.IfExp,ast.Compare,
                    ast.Eq,ast.Subscript,ast.Call,ast.ListComp,ast.comprehension,ast.Store,
                    ast.UnaryOp,ast.USub)) for a in ast.walk(x.value))
                env[x.targets[0].id]=eval(compile(ast.Expression(x.value),filename,'eval'),
                                          dict(env,__builtins__={}))
        return env['M']
    M=ledger('ree4.py','orders',{'M'}, {})
    assert orders[TITS]==[a for a,_ in M]
    assert [d for _,d in M]==[{3:8,13:6}]*2+[{}, {5:12,13:2}, {}, {}, {}, {5:48}]
    text=(ROOT/'ree4.md').read_text('utf8')
    listed=re.findall(r'^\| ([\d,]+) \| (\d+) \|',text,re.M)
    assert [int(x.replace(',','')) for x,n in listed for _ in range(int(n))]==orders[TITS]
    for r,R,ans in [(3,27,F(1,800)),(5,25,F(35,4992)),(13,13,F(33,6400))]:
        assert all((r in y)==(a%R==0) for a,y in M)
        Y=max(y.get(r,0) for _,y in M)
        total=sum(F(a*Y*Y,tc[0]*y[r]**2) for a,y in M if r in y)
        assert total==ans
        print('Tits diagonal',r,Y,total)
    def order(q):return q**6*(q**6-1)*(q*q-1)
    for q in (3,4,5):
        h=f'G2({q})'
        assert centralizers(h)[0]==order(q)
        budget=ledger('g2_check.py','small',{'par','aa','A','E','M'},dict(q=q,order=order))
        assert Counter(orders[h])<=Counter(budget)
        assert Counter(budget)-Counter(orders[h])==Counter([1092,504] if q==5 else [])
    print('Tits: all eight fusion maps checked. G2: only excess charges are 1092, 504 at 5.')

def divisors(n):return [x for x in range(1,n+1) if n%x==0]
def powers(n):
    out=[]
    for d in range(2,n+1):
        if n==1:break
        if n%d==0:
            e=0
            while n%d==0:n//=d;e+=1
            out.extend((d,e))
    return out
def sp(n,q):
    a=n//2
    return q**(a*a)*prod(q**(2*i)-1 for i in range(1,a+1))
def omega(t,n,q):
    a=n//2
    if t==0:return 1 if n==1 else sp(2*a,q)//gcd(2,q-1)
    return q**(a*(a-1))*(q**a-t)*prod(q**(2*i)-1 for i in range(1,a))//gcd(2,q-1)
def gl(n,q,t=1):return q**(n*(n-1)//2)*prod(q**i-t**i for i in range(1,n+1))
def psl(n,q,t=1):return gl(n,q,t)//(q-t)//gcd(n,q-t)
def g2(q):return q**6*(q**6-1)*(q*q-1)
def d4(q):return q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1)

# A projection of the pinned GAP source. Matrix constructors become inert labels.
# Keep the GAP control flow (including every early return), arithmetic and list
# operations. The translation has no file, import or attribute operations.
@dataclass
class Row:
    name: str
    args: tuple=()
    order: int|None=None

def set_size(row,k):
    assert isinstance(row,Row) and row.order is None and k>0
    row.order=k

def copies(row,n):
    assert isinstance(row,Row) and n in (1,2,4,8)
    return [row]*n

def cons(name):
    return lambda *a:Row(name,tuple(a))

class Constituents(dict):
    """Represent only indices explicitly referenced by the GAP dispatcher."""
    def __init__(self,label):
        super().__init__()
        self.label=label
    def __missing__(self,i):
        assert isinstance(i,int) and 0<=i<=2
        self[i]=Row(self.label)
        return self[i]

def erase_generators(s):
    # Only C9 uses lattice files. Retain constituent indices for multiplicities
    # and order assignment. We do not read or evaluate the lattice programs.
    m=re.fullmatch(r'(S|LR) := ReadAsFunction\(Filename\(CM_c9lib, "([^"]+)"\)\)\(\)',s)
    if m:
        return (f"LR := '{m[2]}'" if m[1]=='LR' else f"S := Row('{m[2]}')")
    if s=='S := ModularReductionOfIntegralLattice(LR, q, opts)':
        return 'S := Constituents(LR)'
    if s.startswith('S := AlmostSimpleDefiningCharacteristic_'):
        return "S := Row('"+s.split('_',1)[1].split('(')[0]+"')"
    if s.startswith('S := Group(Concatenation(GeneratorsOfGroup(Chevalley3D4'):
        return "S := Row('3D4')"
    if s=='S := ChevalleyG(q)':return "S := Row('G2',[],g2(q))"
    if s.startswith('A := Group(MTX.'):return "A := Row('G2')"
    if s.startswith('Add(result, ConjugateToStandardForm(Sz(q)'):
        return "Add(result,Row('Sz',[],q**2*(q-1)*(q**2+1)))"
    if s.startswith('l33InOmega :='):
        assert '[13, 0, -10, 0, 1]' in s and s.endswith('= 4')
        return s[:s.index('Length(RootsOfUPol')]+'quartic(p)'
    # These instructions only change bases, construct generator matrices or
    # add scalars for a non-default option never requested here.
    if s.startswith(('S := ConjugateToStandardForm','A := ConjugateToStandardForm',
                     'M := GModuleByMats','C := List(MTX.')):return 'pass'
    if s.startswith(('S := Group(', 'S := GroupByGenerators(', 'A := Group(',
                     'Add(result, Group(')):return 'unavailable()'
    return s

def translate(body):
    body=re.sub(r'#.*','',body)
    body=' '.join(body.split())
    body=re.sub(r'^local [^;]+;','',body).strip()
    body=body.replace('if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;','')
    body=body.replace('not IsBound(opts.all) or opts.all','True')
    for opt in ['special','general','normaliser','novelties']:
        body=body.replace(f'IsBound(opts.{opt}) and opts.{opt}',str(False) if opt!='novelties' else 'novel')
    body=body.replace('C5Conjugators := function(numberOfConjugates) ',
                      'def C5Conjugators(numberOfConjugates) then ')
    body=body.replace('2 * [1..m]','[2*j for j in [1..m]]')
    body=body.replace('PrimePowersInt(q)','[p,e]')
    body=body.replace('Size(ChevalleyG(', 'identity(g2(')
    body=body.replace('Size(Chevalley3D4(RootInt(q, 3)))','d4(p**(e//3))')
    body=body.replace('l / 2','F(l,2)').replace('n / s','F(n,s)')
    body=body.replace('2 * halfOfEvenFactorsOfn','[2*j for j in halfOfEvenFactorsOfn]')
    body=body.replace('[1..m]','through(m)').replace('[1..QuoInt(n, 2)]','through(QuoInt(n, 2))')
    body=body.replace('[1..QuoInt(n - 2, 4)]','through(QuoInt(n - 2, 4))')
    body=re.sub(r'\b(\w+) -> ',r'lambda \1: ',body)
    body=re.sub(r'\b(then|do|else)\b',r'\1;',body)
    out=['def project(n,q,p,e,epsilon,novel):']
    depth=1
    for line in body.split(';'):
        line=line.strip()
        if not line:continue
        if line in ('fi','od','end') or line.startswith(('elif ','else')):depth-=1
        if line in ('fi','od','end'):continue
        block=line.endswith((' then',' do')) or line=='else'
        if block:line=re.sub(r' (then|do)$','',line)+':'
        line=erase_generators(line)
        line=re.sub(r'(?<![<>:])=(?!=)','==',line)
        line=line.replace(':=','=').replace('<>','!=').replace(' mod ',' % ').replace('^','**')
        line=re.sub(r'\b(\w+)\[(\d+)\]',lambda m:f'{m[1]}[{int(m[2])-1}]',line)
        out.append('    '*depth+line)
        if block:depth+=1
    assert depth==1
    return '\n'.join(out)

def read_dispatch(files):
    src=files['gap/ClassicalMaximals.gi']
    assert 'The lists are complete for $n \\leq 12$' in files['gap/ClassicalMaximals.gd']
    assert 'for subset in Combinations(gens) do' in src
    assert 'Concatenation([S], List([1..r - 1]' in src
    assert 'if not (n = 4 and q = 3) then' in src and 'if IsEvenInt(q) then\n            Append(maximalSubgroups, C8SubgroupsSymplecticGroupGeneric' in src
    assert 'Add(maximalSubgroups, SpNonDegenerateImprimitives(n, q, 2))' in src
    assert 'Add(maximalSubgroups, SymplecticSemilinearSp(n, q, 2))' in src
    assert 'for q mod 28 in [1, 27] it should be 2.L2_13.2 with c = 6' in src
    assert 'Table 8.81' in files['doc/errata.xml']
    for typ,sgn in [('O',0),('O+',1),('O-',-1)]:
        assert f'if type = "{typ}" then\n        return MaximalSubgroupClassRepsOrthogonalGroup({sgn}, n, q, opts)' in src
    constructors="""SpStabilizerOfIsotropicSubspace SpStabilizerOfNonDegenerateSubspace
        SpNonDegenerateImprimitives SpIsotropicImprimitives SymplecticSemilinearSp
        UnitarySemilinearSp TensorProductStabilizerInSp SubfieldSp ExtraspecialNormalizerInSp
        TensorInducedDecompositionStabilizerInSp OrthogonalInSp
        OmegaStabilizerOfIsotropicSubspace OmegaStabilizerOfNonDegenerateSubspace
        OmegaStabilizerOfNonSingularVector OmegaNonDegenerateImprimitives
        OmegaIsotropicImprimitives OmegaNonIsometricImprimitives OrthogonalSemilinearOmega
        GammaLMeetOmega UnitarySemilinearOmega SymplecticTensorProductStabilizerInOmega
        OrthogonalTensorProductStabilizerInOmega SubfieldOmega ExtraspecialNormalizerInOmega
        OrthogonalOddTensorInducedDecompositionStabilizerInOmega
        OrthogonalEvenTensorInducedDecompositionStabilizerInOmega
        SymplecticTensorInducedDecompositionStabilizerInOmega""".split()
    env=dict(__builtins__={},Row=Row,Constituents=Constituents,Length=len,through=lambda m:range(1,m+1),
        List=lambda a,fn=None:list(map(fn,a)) if fn else list(a),
        Filtered=lambda a,fn:list(filter(fn,a)),Remove=lambda a,i:a.pop(i-1),
        RemoveSet=lambda a,k:a.remove(k) if k in a else None,
        Difference=lambda a,b:sorted(set(a)-set(b)),DivisorsInt=divisors,PrimePowersInt=powers,
        IsPrimePowerInt=lambda n:len(powers(n))==2,PrimeDivisors=lambda n:powers(n)[::2],
        IsOddInt=lambda n:n%2==1,IsEvenInt=lambda n:n%2==0,QuoInt=lambda a,b:a//b,F=F,
        Gcd=gcd,Add=lambda a,x:a.append(x),Append=lambda a,x:a.extend(x),
        ConjugatesInGeneralGroup=lambda row,c,r:copies(row,r),
        ConjugateSubgroupOmega=lambda t,n,q,row,k:copies(row,k),
        ConjugatesBySubsetsOfGenerators=lambda row,gens:copies(row,2**len(gens)),
        SetSize=set_size,SizeSp=sp,SizeOmega=omega,SizePSp=lambda n,q:sp(n,q)//gcd(2,q-1),
        SizeSL=lambda n,q:gl(n,q)//(q-1),SizePSL=psl,SizePSU=lambda n,q:psl(n,q,-1),
        g2=g2,d4=d4,identity=lambda x:x,
        quartic=lambda p:sum((i**4-10*i*i+13)%p==0 for i in range(p))==4)
    for key in constructors:
        env[key]=cons(key)
    for key in ['NormSpMinusSp','SOMinusOmega','GOMinusSO','NormGOMinusGO']:
        env[key]=cons(key)
    funcs={}
    for kind in ('Symplectic','Orthogonal'):
        blocks=re.findall(r'BindGlobal\("C(\d)Subgroups'+kind+r'GroupGeneric",\s*function\([^\n]+\)\n(.*?)^end\);',src,re.S|re.M)
        assert [int(i) for i,_ in blocks]==([1,2,3,4,5,6,7,8,9] if kind=='Symplectic' else [1,2,3,4,5,6,7,9])
        for i,body in blocks:
            assert 'C'+i+'Subgroups'+kind+'GroupGeneric(' in src
            if kind=='Orthogonal' and i=='9':
                # The orthogonal arguments start at n=7.
                body=body[:body.index('    if n = 3 then')]+'    if n = 7 then'+body.split('    elif n = 7 then',1)[1]
            code=translate(body)
            tree=ast.parse(code)
            for a in ast.walk(tree):
                assert not isinstance(a,(ast.Attribute,ast.Import,ast.ImportFrom,ast.Global,ast.Nonlocal))
                if isinstance(a,ast.Call):
                    assert isinstance(a.func,ast.Name) and a.func.id in {*env,'C5Conjugators','unavailable'},ast.dump(a)
            # No general GAP evaluation. Only this exact, digest-locked source
            # can reach compilation. No Python builtins are exposed.
            ns=env.copy()
            exec(compile(tree,f'<CM {kind} C{i}>','exec'),ns)
            funcs[kind[0],int(i)]=ns['project']
    def run(t,n,p,e,novel=False):
        q=p**e
        k='S' if t=='S' else 'O'
        eps={'S':None,'O':0,'O+':1,'O-':-1}[t]
        assert (k=='S' and n in [4,6,8,10,12]) or (k=='O' and 7<=n<=12)
        if eps==0:assert p%2
        results={}
        for i in range(1,10):
            if novel and i!=9:continue
            if i==8 and (k=='O' or q%2):continue
            if (t,n,q)==('S',4,3) and i in [2,3]:
                row='SpNonDegenerateImprimitives' if i==2 else 'SymplecticSemilinearSp'
                results[i]=[Row(row,(n,q,2))]
            else:
                results[i]=funcs[k,i](n,q,p,e,eps,novel)
            assert all(isinstance(x,Row) and (i!=9 or x.order is not None) for x in results[i]),(t,n,p,e,i,results[i])
        return results
    return run
def standard(files,run):
    tests=files['tst/standard/ClassicalMaximals.tst']
    pat=r'(?m)^gap> NrCheckedMaximals\("(S|O[+-]?)", (\d+), (\d+)\);\s*\n(\d+)\s*$'
    hit=Counter()
    for t,n,q,total in re.findall(pat,tests):
        n,q,total=map(int,[n,q,total])
        if t!='S' and n<7 or n>12:continue
        p,e=powers(q)
        rows=run(t,n,p,e)
        counts={k:len(v) for k,v in rows.items()}
        assert sum(counts.values())==total,(t,n,q,counts,total)
        hit[t,n]+=1
    print('GAP expected counts',sum(hit.values()),sorted(hit.items()))
    assert len(hit)==14 and sum(hit.values())==156

def so(t,n,q):
    if n==1:return 1
    if t==0:return sp(n-1,q)
    return 2*omega(t,n,q)
def go(t,n,q):return so(t,n,q)*gcd(2,q-1)

def formula_reader(files):
    # The line addresses identify the constructors in the locked 1.4 tree.
    # Read the expressions themselves, including multipliers and divisors.
    keys={'R':'Reducible','I':'Imprimitive','L':'Semilinear','F':'Subfield',
          'E':'ExtraspecialNormalizer','T':'TensorProduct'}
    lines={k:files['gap/'+v+'MatrixGroups.gi'].splitlines() for k,v in keys.items()}
    env=dict(__builtins__={},SizeGL=gl,SizeGU=lambda n,q:gl(n,q,-1),
             SizeSO=so,SizeGO=go,SizeOmega=omega,SizeSp=sp,Factorial=factorial,
             QuoInt=lambda x,y:x//y,F=F)
    def parse(k,i):
        line=lines[k][i-1].strip()
        if 'MatrixGroupWithSize(' in line:
            assert line.endswith(');')
            expr=line.split(', gens, ')[1][:-2]
        else:
            assert line.startswith('size := ') and line.endswith(';'),(k,i,line)
            expr=line[8:-1]
        expr=expr.replace('^','**').replace('d / 2','d // 2').replace('1 / 2','F(1,2)')
        expr=expr.replace('SizeGL(m, q) / gcd','F(SizeGL(m, q), gcd)')
        node=ast.parse(expr,mode='eval')
        assert all(isinstance(a,(ast.Expression,ast.BinOp,ast.UnaryOp,ast.USub,ast.Mult,
                   ast.Pow,ast.Add,ast.Sub,ast.Name,ast.Call,ast.Load,ast.Constant,ast.FloorDiv))
                   for a in ast.walk(node))
        return compile(node,f'<{k}:{i}>','eval')
    slots={'R':[468,512,583,586,607,628,808,817,946],
           'I':[263,309,374,380,392,405,504,506],'L':[555,604,810,812,815,895,909],
           'F':[324,338,446],'E':[616,618,653],'T':[133,156,438]}
    slots['I'][1],=[i for i,l in enumerate(lines['I'],1) if 'gens, SizeGL(l, q) * 2' in l]
    code={(k,i):parse(k,i) for k,ii in slots.items() for i in ii}
    assert 'return ConjugateToStandardForm(SO(epsilon, d, q)' in files['gap/ClassicalNormalizerMatrixGroups.gi']
    for s in ['Gcd(2, b, p - 1) = 1','SO(0, d, q0)','Omega(0, d, q0)',
              'IsEvenInt(p) or r <> 2','Omega(epsilon_0, d, q0)','SO(epsilon_0, d, q0)']:
        assert s in files['gap/SubfieldMatrixGroups.gi']
    used=set()
    def size(row,d,q):
        if row.order is not None:return row.order
        a=row.args
        name=row.name
        def read(key,i,**kw):
            used.add((key,i))
            return eval(code[key,i],env,dict(q=q,d=d,**kw))
        if name=='SpStabilizerOfIsotropicSubspace':return read('R',468,k=a[-1])
        if name=='SpStabilizerOfNonDegenerateSubspace':return read('R',512,twok=2*a[-1])
        if name=='OmegaStabilizerOfIsotropicSubspace':
            eps,_,_,k=a
            if k==d//2:
                if q%2:return read('R',607,k=k,t=1 if d%2 else -1)
                return read('R',586,k=k)
            return read('R',628 if q%2 else 583,k=k,epsilon=eps)
        if name=='OmegaStabilizerOfNonDegenerateSubspace':
            eps,_,_,t,k=a
            s=read('R',808,k=k,epsilon_1=t if eps else 0,epsilon_2=eps*t if eps else t)
            return s if q%2 else read('R',817,size=s)
        if name=='OmegaStabilizerOfNonSingularVector':return read('R',946)
        if name=='SpNonDegenerateImprimitives':return read('I',263,m=d//a[2],t=a[2])
        if name=='SpIsotropicImprimitives':return read('I',slots['I'][1],l=d//2)
        if name=='SymplecticSemilinearSp':return read('L',555,m=d//a[2],s=a[2])
        if name=='UnitarySemilinearSp':return read('L',604)
        if name=='OrthogonalInSp':return so(a[0],d,q)
        if name=='TensorProductStabilizerInSp':
            x=read('T',133,epsilon=a[0],d1=a[1],d2=a[2])
            return x if a[2]%2 else read('T',156,size=x)
        if name=='SubfieldSp':
            _,p,e,f=a
            return read('F',338 if e==2*f and p%2 else 324,q0=p**f)
        if name=='SubfieldOmega':
            eps,_,p,e,f,t=a
            u=p**f
            if e!=2*f or p==2:return omega(t,d,u)
            if eps==0 or t==-1:return so(t,d,u)
            return read('F',446,epsilon_0=t,q0=u)
        if name=='ExtraspecialNormalizerInSp':return read('E',616 if q%8 in (1,7) else 618,m=a[0])
        if name=='ExtraspecialNormalizerInOmega':
            assert q%8 in (1,7)
            return read('E',653,m=a[0])
        if name=='OmegaNonDegenerateImprimitives':
            t=a[-1]
            if d==t:
                x=read('I',374,t=t)
                return read('I',380,size=x) if q%8 in (1,7) else x
            x=read('I',392,t=t,m=d//t,epsilon_0=a[-2])
            return read('I',405,t=t,size=x) if q%2 else x
        if name=='OmegaIsotropicImprimitives':
            return read('I',506,size=read('I',504,m=4,gcd=gcd(q-1,2)))
        if name=='OrthogonalSemilinearOmega':return read('L',895 if a[0]==1 else 909)
        if name=='UnitarySemilinearOmega':
            x=read('L',812,size=read('L',810))
            return x if q%2 else read('L',815,size=x)
        if name=='SymplecticTensorProductStabilizerInOmega':return read('T',438,d1=2,d2=4)
        raise ValueError(row)
    return size,used,set(code)

def expected(t,n,p,e,novel=False):
    """Independent inventory of the five low-degree families, in the matrix cover.

    Keys include sign, subspace dimension or extension parameters, so two rows
    of the same order are not identified. C9 keys are lattice or module names.
    """
    q=p**e
    odd=p!=2
    z=2 if odd else 1
    pm=q%8 in (1,7)
    out=Counter()
    def put(i,name,args,h,count=1):
        out[i,name,tuple(args),h]+=count
    def c(name,h,count=1):put(9,name,(),h,count)
    if novel:
        if t=='S' and n==4 and q==7:c('SymplecticSL2',336)
        if t=='S' and n==6:
            if e==1 and not pm and p%5 in (1,4) and odd:c('sl25d6.g',120)
            if q==9:c('sl27d6.g',336,2)
            if e==1 and p%60 in (19,29,31,41):c('u33d6.g',12096)
        return out
    # Compute parabolic orders independently by successive choices of a flag.
    eps={'S':None,'O':0,'O+':1,'O-':-1}[t]
    g=sp(n,q) if t=='S' else omega(eps,n,q)
    def flag(k):
        v=1
        for i in range(k):
            d=n-2*i
            if t in ('S','O'):v*=q**(d-d%2)-1
            else:v*=(q**(d//2)-eps)*(q**(d//2-1)+eps)
        if t=='O+' and k==4:v//=2
        num=g*prod(q**j-1 for j in range(1,k+1))
        assert num%v==0
        return num//v
    if t=='S':
        m=n//2
        for k in range(1,m+1):put(1,'SpStabilizerOfIsotropicSubspace',(n,q,k),flag(k))
        if m==3:put(1,'SpStabilizerOfNonDegenerateSubspace',(6,q,1),sp(2,q)*sp(4,q))
        if q>2:put(2,'SpNonDegenerateImprimitives',(n,q,m),factorial(m)*(q**3-q)**m)
        if odd and (n,q)!=(4,3):
            put(2,'SpIsotropicImprimitives',(n,q),2*gl(m,q))
            put(3,'UnitarySemilinearSp',(n,q),2*gl(m,q,-1))
        put(3,'SymplecticSemilinearSp',(n,q,m),m*q**m*(q**(2*m)-1))
        if n==6 and odd and q>3:put(4,'TensorProductStabilizerInSp',(0,2,3,q),(q**3-q)**2)
        for b in powers(e)[::2]:
            a=2 if odd and b==2 else 1
            put(5,'SubfieldSp',(n,p,e,e//b),a*sp(n,p**(e//b)),a)
        if n==4 and odd and e==1:
            put(6,'ExtraspecialNormalizerInSp',(2,q),3840 if pm else 1920,2 if pm else 1)
        if not odd:
            for j in (-1,1):put(8,'OrthogonalInSp',(j,n,q),2*q**(m*(m-1))*(q**m-j)*prod(q**(2*i)-1 for i in range(1,m)))
        if n==4:
            if e==1 and p>=5 and p!=7:
                big=p%12 in (1,11)
                c('2a6d4.g',1440 if big else 720,2 if big else 1)
            if q==7:c('2a7d4.g',5040)
            if p>=5 and q>7:c('SymplecticSL2',q**3-q)
            if p==2 and e%2 and e>=3:c('Sz',q*q*(q*q+1)*(q-1))
        else:
            if e==1 and odd:
                if pm:c('sl25d6.g',240,2)
                elif p%5 in (2,3):c('sl25d6.g',120)
                if p%12 in (1,11):c('u33d6.g',24192,2)
                elif p%12 in (5,7) and p%5 in (2,3):c('u33d6.g',12096)
            if e==1 and p%16 in (1,15):c('sl27d6.g',672,4)
            elif (e==1 and pm and p!=7) or (e==2 and p%8 in (3,5) and p!=3):c('sl27d6.g',336,2)
            if odd and p!=13 and e==(1 if pow(p,6,13)==1 else 2):c('sl213d6.g',2184,2)
            if odd and e==(1 if p%5 in (0,1,4) else 2):c('2j2d6.g',1209600,1 if p==5 else 2)
            if q==9:c('2a7d6f9.g',5040,2)
            if p>=7:c('SymplecticSL2',q**3-q)
            if p==2:c('G2',g2(q))
        return out

    for k in ([1,2,4] if eps==1 else [1,2,3]):
        put(1,'OmegaStabilizerOfIsotropicSubspace',(eps,n,q,k),flag(k),2 if k==4 else 1)
    def nd(j,k,h,count=1):put(1,'OmegaStabilizerOfNonDegenerateSubspace',(eps,n,q,j,k),h,count)
    if t=='O':
        for k in [1,3,5]:
            for j in (1,-1):
                if (k,j,q)!=(5,1,3):nd(j,k,sp(k-1,q)*so(j,n-k,q))
        if e==1:
            put(2,'OmegaNonDegenerateImprimitives',(0,7,q,0,7),322560 if pm else 161280,2 if pm else 1)
            c('s62d7.g',1451520,2)
        if q==3:c('a9d8.g',362880,2)
        c('G2',g2(q),2)
    else:
        if odd:
            for k in (1,3):nd(0,k,sp(k-1,q)*sp(n-k-1,q),2)
        else:put(1,'OmegaStabilizerOfNonSingularVector',(eps,8,q),sp(6,q))
        for j,k in [(1,2),(-1,2)]+([(1,4)] if eps==-1 else []):
            if j==1 and k==2 and q<=3:continue
            nd(j,k,go(j,k,q)*go(j*eps,8-k,q)//(2*z))
        put(3,'OrthogonalSemilinearOmega',(eps,eps,8,q),
            (4 if eps==1 else 2)*omega(eps,4,q*q),2 if eps==1 else 1)
        if eps==1:
            if odd and e==1 and pm:
                put(2,'OmegaNonDegenerateImprimitives',(1,8,q,0,8),2**7*factorial(8),4)
                put(6,'ExtraspecialNormalizerInOmega',(3,q),128*40320,8)
            for j,k in [(1,2),(-1,2),(1,4),(-1,4)]:
                if j==1 and ((k==2 and q<=5) or (k==4 and q==2)):continue
                if (j,k,q)==(-1,2,3):continue
                b=8//k
                put(2,'OmegaNonDegenerateImprimitives',(1,8,q,j,b),go(j,k,q)**b*factorial(b)//(2*z))
            if q>3:put(2,'OmegaIsotropicImprimitives',(8,q),2*gl(4,q)//z,2)
            put(3,'UnitarySemilinearOmega',(8,q),2*gl(4,q,-1)//z,2)
            if odd:put(4,'SymplecticTensorProductStabilizerInOmega',(2,4,q),sp(2,q)*sp(4,q),4)
            if odd and e==1:c('2o8+2d8.g',348364800,4)
            if q==2:
                c('a9d8.g',181440)
                c('2a9d8.g',181440,2)
            if q==5:
                c('a10d9.g',3628800,4)
                c('2a10d16.g',3628800,8)
                c('2sz8d8f5.g',58240,8)
            if q!=2 and p!=3:
                j=1 if q%3==1 else -1
                c('l3qdim8' if j==1 else 'u3qdim8',z*q**3*(q*q-1)*(q**3-j),z*z)
            if e%3==0:c('3D4',z*d4(p**(e//3)),2*z*z)
            c('TwoO7',sp(6,q),2*z)
            if e%2==0:c('TwoOminus8',z*omega(-1,8,p**(e//2)),2*z)
        elif p!=3:
            j=1 if q%3==2 else -1
            c('l3qdim8' if j==1 else 'u3qdim8',q**3*(q*q-1)*(q**3-j),z)
    for b in powers(e)[::2]:
        f=e//b
        u=p**f
        def sub(j,h,count):put(5,'SubfieldOmega',(eps,n,p,e,f,j),h,count)
        if b!=2:sub(eps,omega(eps,n,u),1)
        elif eps==0:sub(0,sp(6,u),2)
        elif eps==1:
            sub(1,z*z*omega(1,n,u),z*z)
            sub(-1,z*omega(-1,n,u),z)
    return out

LOW=[('S',4),('S',6),('O',7),('O+',8),('O-',8)]
def charge(t,n,p,e,ledger):
    q=p**e
    eps={'S':None,'O':0,'O+':1,'O-':-1}[t]
    g=sp(n,q) if t=='S' else omega(eps,n,q)
    z=gcd(2,q-1) if t in ('S','O+') else 1
    total=Counter()
    for (i,name,a,h),c in ledger.items():
        assert 1<h<g and g%h==0 and h%z==0,(t,n,p,e,i,name,h)
        if i==1:continue
        if i==5:
            b=e//(a[3] if t=='S' else a[4])
            total['quad' if b==2 else 'odd']+=h*c
        elif n==4:
            if i==8 or name in ('SpNonDegenerateImprimitives','SymplecticSemilinearSp'):
                assert h in (2*(q**3-q)**2,2*q*q*(q**4-1))
                assert 3*g>=q**4*h
                total['big']+=c
            elif i in (2,3):assert c==1 and h<3*q**4
            elif name=='SymplecticSL2':assert c*h<q**3
            elif name=='Sz':assert c*h<q**5
            else:total['fixed']+=c*h
        elif n in (6,7):
            if i==8:continue
            if name=='G2':total['g2']+=c*h
            elif t=='S' and (i in (2,3,4) or name=='SymplecticSL2'):
                total['variable']+=c*h
            else:total['fixed']+=c*h
        elif t=='O-':
            if i==3:assert c==1 and h==2*omega(-1,4,q*q) and h<=2*q**12
            else:
                assert i==9 and name in ('l3qdim8','u3qdim8')
                total['A2']+=c*h
        else:
            if name in ('TwoO7','OmegaIsotropicImprimitives','UnitarySemilinearOmega'):
                total[name]+=c
            elif i in (2,3,4,6):
                assert h<={2:9*q**12,3:5*q**12,4:q**13,6:128*40320}[i]
                total[i]+=c
            elif name=='TwoOminus8':total['sqrt']+=c*h
            elif name=='3D4':total['cube']+=c*h
            elif name in ('l3qdim8','u3qdim8'):total['A2']+=c*h
            else:
                assert i==9
                total['fixed']+=c*h
    if n==4:
        assert total['big']<=4 and total['fixed']<=20000
        assert total['quad']+total['odd']<=8*q**5
    if n in (6,7):
        assert total['quad']<=4*q**11 and total['odd']<=4*q**8
        assert total['variable']<13*q**9 and total['g2']<2*q**14
        assert total['fixed']<=10**7
    if t=='O-':
        assert not total['quad'] and total['odd']<=2*q**10 and total['A2']<2*q**8
    if t=='O+':
        assert total['TwoO7']==2*z
        assert total['OmegaIsotropicImprimitives']==total['UnitarySemilinearOmega']==2
        assert all(total[i]<=b for i,b in [(2,8),(3,2),(4,4),(6,8)])
        assert total['quad']<=80*q**14 and total['odd']<=80*q**11
        assert total['sqrt']<=16*q**14 and total['cube']<=32*q**10
        assert total['A2']<=8*q**8 and total['fixed']<15*10**8
    return total

def representatives():
    # Every reduced residue class mod lcm(16,12,5,13,60)=3120.
    # Include small primes separately to keep equality and threshold tests.
    from math import isqrt
    primes={}
    for p in range(17,200001,2):
        if gcd(p,3120)==1 and p%3120 not in primes and all(p%d for d in range(3,isqrt(p)+1,2)):
            primes[p%3120]=p
        if len(primes)==768:break
    assert set(primes)=={i for i in range(3120) if gcd(i,3120)==1}
    return [2,3,5,7,11,13]+sorted(primes.values())

def compare(files,run):
    size,used,formulae=formula_reader(files)
    reps=representatives()
    print('Residues',len(reps)-6,'plus six small primes, maximum representative',max(reps))
    observed={}
    for t,n in LOW:
        labels=set()
        novel_labels=set()
        cells=rows=nc=0
        examples={}
        for p in reps:
            if t=='O' and p==2:continue
            # f=1,2 are special. Above 2 the non-subfield decisions are
            # periodic modulo 6. Additional tests exercise several C5 iterations.
            for e in list(range(1,9))+([9,10,12,15,30] if p in (2,3,5,7) else []):
                q=p**e
                if (t,n,q)==('S',4,2):continue
                for novelty in (False,True):
                    computed=run(t,n,p,e,novelty)
                    actual=Counter((i,r.name,tuple(r.args),size(r,n,q)) for i,v in computed.items() for r in v)
                    reference=expected(t,n,p,e,novelty)
                    assert actual==reference,(t,n,p,e,novelty,actual-reference,reference-actual)
                    if novelty:
                        novel_labels.update(k[1] for k in actual)
                        nc+=sum(actual.values())
                        continue
                    cells+=1
                    rows+=sum(actual.values())
                    labels.update(k[1] for k in actual)
                    if q>={4:17,6:7,7:7,8:5}[n]:
                        charge(t,n,p,e,actual)
                    if q in (5,7,8,9,17,25,27,49):
                        examples[q]=[len(computed.get(i,[])) for i in range(1,10)]
        observed[t,n]=(cells,rows,nc)
        print(t,n,cells,'cells,',rows,'ordinary rows,',nc,'novelty rows (excluded)')
        print('  constructors',sorted(labels),'C9 novelties',sorted(novel_labels))
        print('  sample counts C1..C9',dict(sorted(examples.items())))
    assert observed=={('S',4):(6211,55102,1),('S',6):(6212,78358,387),
                      ('O',7):(6199,80209,0),('O+',8):(6212,252936,0),
                      ('O-',8):(6212,83800,0)}
    print('Total cells / ordinary rows / C9 novelty occurrences:',tuple(map(sum,zip(*observed.values()))))
    assert used==formulae-{('T',156)}  # d2=3 in Sp6, hence no even-d2 multiplier
    print(len(used),'geometric size expressions exercised')

def higher(files,run):
    from rank_bounds import count_bound, extra
    # These dimensions use uniform class bounds in rank_bounds.md, with a
    # separate allowance for the two specified families of FPR exceptions.
    for p,e,k,h in [(3,3,6,4368),(5,3,3,2184)]:
        rows=run('S',12,p,e)[9]
        assert [r.order for r in rows if r.name=='sl213d12.g']==[h]*k
    assert [r.order for r in run('O+',12,107,1)[9] if r.name=='l33d12.g']==[22464]*8
    assert [r.order for r in run('S',12,5,2)[9] if r.name=='sp4qdim12']==[sp(4,25)]
    assert not any(r.name.startswith('l211') for r in run('O-',10,7,1)[9])
    print('Table 8.81 corrected split: q=27, 6 x 4368; q=125, 3 x 2184. Further 1.4 regressions passed.')
    checked=0
    for t,n in [('S',8),('O',9),('O',11)]+[(t,n) for t in ('S','O+','O-') for n in (10,12)]:
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,107):
            if t=='O' and p==2:continue
            for e in (1,2,3,4,5,6):
                q=p**e
                rows=run(t,n,p,e)
                sigma=2 if t=='S' else 8
                g=sp(n,q) if t=='S' else omega({'O':0,'O+':1,'O-':-1}[t],n,q)
                assert all(1<r.order<g and g%r.order==0 for r in rows[9]),(t,n,q,rows[9])
                assert len(rows[9])<=sigma*(15*n+35)+n
                kind={'S':'S','O':'B','O+':'+','O-':'-'}[t]
                allrows=sum(len(a) for a in rows.values())
                assert allrows<=count_bound(n,q,omit=True)<=count_bound(n,q)
                special=0
                for i in (2,3):
                    for r in rows[i]:
                        if t=='S' and r.name in ('SpNonDegenerateImprimitives','SymplecticSemilinearSp') and r.args[-1]==2:
                            assert n%4==0
                            special+=1
                        if r.name in ('OmegaIsotropicImprimitives','UnitarySemilinearOmega'):
                            assert t==('O+' if r.name=='OmegaIsotropicImprimitives' or n%4==0 else 'O-')
                            special+=1
                assert special<=extra(n,kind),(t,n,p,e,special,extra(n,kind))
                checked+=1
    assert checked==852
    print('Additional dimension 8–12 checks against uniform allowances:',checked,'models')

def triality():
    # Twice the fundamental coweights. Enumerate the 24 roots and the three
    # Weyl orbits on coweights. Split D4 uses a diagram cycle, not q times it.
    from itertools import permutations,product
    nodes=[(1,-1,0,0),(0,1,-1,0),(0,0,1,-1),(0,0,1,1)]
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    def pair(v):return tuple(dot(v,a) for a in nodes)
    def shift(v):
        a,b,c,d=pair(v)
        # New pairings (d,b,a,c), i.e. 0 -> 2 -> 3 -> 0.
        assert (a+c)%2==0
        u=(a+c)//2
        return (u+b+d,u+b,u,(c-a)//2)
    def orbit(v):
        return {tuple(a*b for a,b in zip(w,s)) for w in permutations(v)
                for s in product((-1,1),repeat=4) if prod(s)==1}
    roots=orbit((1,1,0,0))
    orbits=[orbit(v) for v in [(2,0,0,0),(1,1,1,-1),(1,1,1,1)]]
    assert len(roots)==24 and [len(x) for x in orbits]==[8]*3 and len(set.union(*orbits))==24
    for i,X in enumerate(orbits):
        assert {shift(x) for x in X}==orbits[(i+1)%3]
    assert {shift(x) for x in roots}==roots
    for v in set.union(roots,*orbits):
        assert shift(shift(shift(v)))==v and dot(v,v)==dot(shift(v),shift(v))
    assert all(sum(dot(w,v)==0 for w in orbits[0])==6 for v in orbits[0])
    assert all({w[0] for w in X}=={-1,1} and
               all(len({w for w in X if w[0]==j})==4 for j in (-1,1)) for X in orbits[1:])
    print('D4: outer-node cycle, all roots, three eight-weight orbits, six fixed coordinates, 4+4 spin restriction')

def split_margin():
    from rank_bounds import profiles, lines, moving
    # Read the general budget from the actual endpoint program, and the
    # alternative from the appendix. Match their integer coefficients exactly.
    tree=ast.parse((ROOT/'low_rank.py').read_text('utf8'))
    fn,=[i for i in tree.body if isinstance(i,ast.FunctionDef) and i.name=='d4']
    m,=[i.value for i in fn.body if isinstance(i,ast.Assign) and i.targets[0].id=='m']
    def coeff(node):
        if isinstance(node,ast.Constant):
            assert type(node.value)==int and node.value>0
            return Counter({0:node.value})
        if isinstance(node,ast.Name):
            assert node.id=='q'
            return Counter({1:1})
        assert isinstance(node,ast.BinOp)
        a,b=coeff(node.left),coeff(node.right)
        if isinstance(node.op,ast.Add):return a+b
        if isinstance(node.op,ast.Pow):
            assert set(b)=={0} and len(a)==1 and b[0]<=20
            k,v=next(iter(a.items()))
            return Counter({k*b[0]:v**b[0]})
        assert isinstance(node.op,ast.Mult)
        out=Counter()
        for i,c in a.items():
            for j,d in b.items():out[i+j]+=c*d
        return out
    B=coeff(m)
    md=(ROOT/'classical_rows.md').read_text('utf8')
    expr,=re.findall(r'^ B_\* =(.+)$',md,re.M)
    expr=expr.replace('{','').replace('}','').replace(r'\cdot','*').replace('q','*q').replace('^','**')
    star=coeff(ast.parse(expr,mode='eval').body)
    assert B=={15:16,14:80,13:128,12:1200,11:128,9:208,0:211*10**10}
    assert star=={14:96,13:4,12:82,11:80,10:32,8:8,0:16*10**8}
    # Summation by parts gives B-star as a nonnegative combination of
    # q^k-q^(k-1), k>=1, and a positive constant. Valid for all q>=1.
    acc=0
    for k in range(15,-1,-1):
        acc+=B[k]-star[k]
        assert acc>=0
    assert acc>0
    q=5
    ps=list(profiles(8,'+'))
    a=3*(lines(8,'+',q,ps)+moving(8,'+',q,ps))
    def cost(c):return sum(v*q**k for k,v in c.items())
    def risk(c):return a+F(21,10)**2*F(20*cost(c),9*q**20)
    assert cost(star)==616661718750
    assert risk(B)==F(3381803234986973,3941802978515625)<F(9,10)
    assert risk(star)==F(2196684283916723,3941802978515625)<F(14,25)
    assert str(risk(star)) in md
    print('Split D4 at q=5, subspaces / original / source inventory:',a,risk(B),risk(star))

def manuscript_tables():
    # Count and order columns of the three explicit low-degree tables.
    # Field predicates and parameterized rows are encoded in expected().
    md=(ROOT/'classical_rows.md').read_text('utf8')
    blocks=re.findall(r'(?m)(?:^\|[^\n]*\|\n)+',md)
    def body(b):
        return [[c.strip() for c in line[1:-1].split('|')] for line in b.splitlines()[2:]]
    four,six,eight=map(body,blocks)
    assert [i[2:] for i in four]==[['2','1440'],['1','720'],['1','5040'],
             ['1',r'\(q^3-q\)'],['1',r'\(q^2(q^2+1)(q-1)\)']]
    assert [i[2:] for i in six]==[['2','240'],['1','120'],['4','672'],['2','336'],
             ['2','2184'],['2','24192'],['1','12096'],
             [r'2 except 1 at \(p=5\)','1209600'],['2','5040']]
    assert [i[0] for i in eight]==list('22233469999999')
    assert [i[2] for i in eight]==['4','1 per case, omitting the plus planes at 5',
            '2','2','2','4','8','4','4 and 8','8',r'\(z^2\)',r'\(2z^2\)',r'\(2z\)',r'\(2z\)']
    print('Classical manuscript tables: 5 + 9 + 14 entries, order and class columns checked.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--classical',type=Path,default=SOURCE/'ClassicalMaximals-1.4.zip')
    parser.add_argument('--ctbllib',type=Path,default=SOURCE/'ctbllib-1.3.11.tar.gz')
    args=parser.parse_args()
    files=read_cm(args.classical)
    run=read_dispatch(files)
    manuscript_tables()
    standard(files,run)
    compare(files,run)
    higher(files,run)
    triality()
    split_margin()
    read_tables(args.ctbllib)
    print('PASS: source reconciliation and allowance checks.')

if __name__=='__main__':main()
