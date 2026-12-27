"""Read ClassicalMaximals 1.4 as a finite program on dimensions and fields.

Only compile the pinned branch language. Actual matrix constructions become
typed records. Conjugation becomes repetition with the prescribed multiplicity.
No matrix group, irreducibility or maximality oracle is involved.
"""
if not __debug__:
    raise RuntimeError('Enable assertions')
import ast, hashlib, re, math
from functools import cache
from fractions import Fraction
from pathlib import Path
import sympy as sy
ROOT=Path(__file__).resolve().parent
PIN='7f08645e4160a386d5f947b2ae4dbe0582758e5396d12c8239d45cc69f4429f7'
TYPES=dict(L='SpecialLinear',U='SpecialUnitary',S='Symplectic',O='Orthogonal')
FILES=['Reducible','Imprimitive','Semilinear','TensorProduct','Subfield',
       'ExtraspecialNormalizer','TensorInduced','ClassicalNormalizer']
@cache
def prime_data(n):
    return tuple(sorted((int(r),int(e)) for r,e in sy.factorint(n).items()))
def ordermod(p,r):
    if math.gcd(p,r)!=1:return None
    return int(sy.n_order(p,r))
def copies(g,n):
    assert n==int(n) and n>0
    return [g]*int(n)
def scalar(a,b):
    if type(b)==list:return [a*x for x in b]
    return a*b
class Exact(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        name='Fraction' if isinstance(node.op,ast.Div) else 'scalar' if isinstance(node.op,ast.Mult) else ''
        if not name:return node
        return ast.copy_location(ast.Call(ast.Name(name,ast.Load()),[node.left,node.right],[]),node)
def builtins():
    return dict(__builtins__={},opts=None,all=True,scalar=scalar,Fraction=Fraction,
        IsPrimeInt=sy.isprime,IsEvenInt=lambda x:x%2==0,IsOddInt=lambda x:x%2==1,
        Length=len,QuoInt=lambda x,y:x//y,QuoCeil=lambda x,y:-(-x//y),
        DivisorsInt=lambda n:list(map(int,sy.divisors(n))),
        PrimePowersInt=lambda n:[x for pair in prime_data(n) for x in pair],
        PrimeDivisors=lambda n:[r for r,_ in prime_data(n)],
        IsPrimePowerInt=lambda n:len(prime_data(n))==1,
        Gcd=lambda *a:math.gcd(*(a[0] if len(a)==1 and type(a[0])==list else a)),
        OrderMod=ordermod,RootInt=lambda n,d:int(sy.integer_nthroot(n,d)[0]),
        List=lambda a,f=lambda x:x:list(map(f,a)),Filtered=lambda a,f:list(filter(f,a)),
        Difference=lambda a,b:[x for x in a if x not in b],
        Select=lambda a,ids:[a[i-1] for i in ids],
        RemoveSet=lambda a,i:a.remove(i) if i in a else None,Remove=lambda a,i:a.pop(i-1),
        Add=lambda a,b:a.append(b),Append=lambda a,b:a.extend(b),Range=lambda i,j:list(range(i,j+1)),
        ConjugatesInGeneralGroup=lambda G,T,k:copies(G,k),
        ConjugateSubgroupOmega=lambda e,n,q,G,k:copies(G,k),
        ConjugatesBySubsetsOfGenerators=lambda G,gens:copies(G,2**len(gens)),
        GLMinusSL=lambda *a:1,GUMinusSU=lambda *a:1,NormSpMinusSp=lambda *a:1,
        SOMinusOmega=lambda *a:1,NormGOMinusGO=lambda *a:1,GOMinusSO=lambda *a:1)
def generate(name,args,src,env):
    # Options are fixed at all=true, classes 1..8. Skip the public
    # argument validation, not the field/dimension exceptions.
    s=re.sub(r'#.*','',src)
    s=re.sub(r'\blocal\b[^;]*;','',s)
    s=s.replace('if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;','')
    s=s.replace('all := not IsBound(opts.all) or opts.all;','')
    s=s.replace('opts.classes','[1,2,3,4,5,6,7,8]')
    s=re.sub(r'\b(\w+)\{([^}]+)\}',r'Select(\1,\2)',s)
    s=re.sub(r'\[([^][;]+?)\.\.([^][;]+?)\]',r'Range(\1,\2)',s)
    s=re.sub(r'\b(\w+)\[(\d+)\]',lambda m:m[1]+'['+str(int(m[2])-1)+']',s)
    s=re.sub(r'\b(\w+)\s*->',r'lambda \1:',s)
    s=re.sub(r'(?<![<>:])=', '==',s).replace('<>','!=').replace(':=','=')
    s=s.replace('^','**').replace(' mod ',' % ')
    s=re.sub(r'C5Conjugators\s*=\s*function\(numberOfConjugates\)',
             'def C5Conjugators(numberOfConjugates) then',s)
    s=re.sub(r'\s+',' ',s.strip())
    s=re.sub(r'\b(then|do)\b',':;',s)
    s=re.sub(r'\belse\b','else:;',s)
    depth=1;out=['def '+name+'('+args+'):']
    for a in s.split(';'):
        a=a.strip()
        if not a:continue
        if a in ['fi','od','end']:depth-=1;continue
        if a.startswith(('elif ','else:')):depth-=1
        assert depth>0
        out.append('    '*depth+a)
        if a.endswith(':'):depth+=1
    assert depth==1,(name,depth)
    code='\n'.join(out)
    # Every identifier for an executable call must be known. Only audited
    # literals from the pinned source are compiled, never user expressions.
    tree=ast.parse(code)
    for n in ast.walk(tree):
        assert not isinstance(n,(ast.Attribute,ast.Import,ast.ImportFrom,ast.Global))
        if isinstance(n,ast.Call):
            assert isinstance(n.func,ast.Name) and n.func.id in {*env,'C5Conjugators','Error'},(name,ast.unparse(n))
    exec(compile(ast.fix_missing_locations(Exact().visit(tree)),name,'exec'),env)
    return code
def load(folder):
    gap=Path(folder)/'gap'
    data=sorted(gap.glob('*.gi'))
    if hashlib.sha256(b''.join(f.read_bytes() for f in data)).hexdigest()!=PIN:
        raise ValueError('ClassicalMaximals .gi snapshot changed; re-audit field conditions')
    raw=(gap/'ClassicalMaximals.gi').read_text(encoding='utf8')
    assert 'Version := "1.4"' in (gap.parent/'PackageInfo.g').read_text(encoding='utf8')
    env=builtins(); defs={};out={};sites={};used=set()
    for k,label in enumerate(FILES,1):
        f=gap/(label+'MatrixGroups.gi')
        for match in re.finditer(r'(?:BindGlobal|InstallGlobalFunction)\(\s*"?(\w+)',f.read_text(encoding='utf8')):
            defs[match[1]]=k
    rx=re.compile(r'(?ms)^(?:BindGlobal|InstallGlobalFunction)\("?((?:C([1-8])Subgroups(\w+)GroupGeneric|MaximalSubgroupClassReps(\w+)Group))"?,\s*function\([^\n]*\)\n(.*?)^end\);')
    for m in rx.finditer(raw):
        fun,c,group,public,src=m.groups()
        tag=next(k for k,v in TYPES.items() if v==(group or public))
        start=raw.count('\n',0,m.start(5))+1
        if public:
            pos=src.index('maximalSubgroups := [];')
            start+=src.count('\n',0,pos)
            src=src[pos:src.index('if 9 in opts.classes')]+'return maximalSubgroups;'
        src=re.sub('#.*','',src)
        refs=[]
        def repl(hit):
            label=hit[1]
            if label not in defs:return hit[0]
            kind=defs[label];assert not c or int(c)==kind
            lineno=start+src.count('\n',0,hit.start())
            ident=f'{tag}{kind}.{lineno}.{len(refs)}'
            assert ident not in sites
            refs.append(ident)
            sites[ident]=dict(type=tag,category=kind,constructor=label,line=lineno,function=fun)
            def record(*args):
                used.add(ident)
                return (ident,label,tuple(args))
            env['emit'+str(len(sites))]=record
            return 'emit'+str(len(sites))+'('
        traced=re.sub(r'\b(\w+)\s*\(',repl,src)
        args=('epsilon,' if tag=='O' else '')+'n,q,opts=None'
        out[fun]=dict(calls=refs,program=generate(fun,args,traced,env))
    assert len(out)==34
    for tag,kind in TYPES.items():
        fn='MaximalSubgroupClassReps'+kind+'Group'
        listed={f'C{i}Subgroups{kind}GroupGeneric' for i in range(1,9)
                if not (i==8 and tag in 'UO')}
        assert set(re.findall(r'C[1-8]Subgroups\w+GroupGeneric',out[fn]['program']))==listed
        env[tag]=env[fn]
    # Also project the genuine C9 branch in split dimension eight. Replace
    # the matrix objects only, retaining the test and multiplicity code.
    src=raw.split('elif n = 8 then')[-1].split('if epsilon = 1 then',1)[1].split('elif epsilon = -1 then')[0]
    assert 'Chevalley3D4' in src and 'TwoOminus8' in src
    src=re.sub(r'#.*','',src)
    src=re.sub(r'(?:LR|S) := ReadAsFunction\(Filename\(CM_c9lib, "([^"]+)"\)\)\(\);',r'S := "\1";',src)
    src=re.sub(r'S := ModularReductionOfIntegralLattice[^;]+;','',src).replace('S[1]','S')
    src=re.sub(r'S := Group\(Concatenation\(GeneratorsOfGroup\(Chevalley3D4[^;]*;',r'S := "trial";',src)
    src=re.sub(r'S := AlmostSimpleDefiningCharacteristic_(\w+)\([^;]*;',r'S := "\1";',src)
    src=re.sub(r'S := (?:ConjugateToStandardForm|GroupByGenerators)[^;]*;','S := S;',src)
    src=re.sub(r'size := [^;]+;','size := 0;',src)
    src=re.sub(r'SetSize\([^;]+;','',src)
    env.update(novelties=False,normaliser=False,general=False,special=False,
               generatorSOMinusOmega=1,generatorGOMinusSO=2,generatorNormGOMinusGO=3)
    out['D4C9']=dict(program=generate('D4C9','q,p,e','result := []; '+src+'return result;',env))
    return env,sites,out,used

