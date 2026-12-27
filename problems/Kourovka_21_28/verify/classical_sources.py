"""Independent index to the two Holt--Roney-Dougal KL family lists.
The text anchors check the cited edition, the shape translation is mathematical.
"""
if not __debug__:
    raise RuntimeError("Enable assertions")
import ast,hashlib,pymupdf
from collections import Counter
from gap_rows import ROOT

# Each list item groups just those clauses of the indicated printed row
# with the same hypothesis on the ambient natural module.
HR={
'HR05':('f21821715d8e1367fd9b2a7e3b9ab6deeb0375a1d1f1d7f14b4bd156a9ea9d85',[
 (9,'Table 1: Maximal reducible',[
  'L SLStabilizerOfSubspace','S SpStabilizerOfIsotropicSubspace','U SUStabilizerOfIsotropicSubspace',
  'L flag','L unequal-complements','S SpStabilizerOfNonDegenerateSubspace','U SUStabilizerOfNonDegenerateSubspace']),
 (13,'Table 2: Maximal imprimitive',[
  'L ImprimitivesMeetSL','S SpNonDegenerateImprimitives','S SpIsotropicImprimitives',
  'U SUNonDegenerateImprimitives','U SUIsotropicImprimitives']),
 (16,'6. Semilinear groups',[
  'L GammaLMeetSL','U GammaLMeetSU','S SymplecticSemilinearSp','S UnitarySemilinearSp']),
 (18,'7. Tensor product',[
  'L TensorProductStabilizerInSL','U TensorProductStabilizerInSU','S TensorProductStabilizerInSp']),
 (20,'Table 4.5.A',[
  'L SubfieldSL','U UnitarySubfieldSU','S SubfieldSp','U OrthogonalSubfieldSU','U SymplecticSubfieldSU']),
 (24,'Table 3: Structure of extraspecial',[
  'L ExtraspecialNormalizerInSL r-odd','U ExtraspecialNormalizerInSU r-odd',
  'L ExtraspecialNormalizerInSL r2-D>=4','U ExtraspecialNormalizerInSU r2',
  'L ExtraspecialNormalizerInSL r2-D2','S ExtraspecialNormalizerInSp']),
 (27,'10. Tensor-induced groups',[
  'L TensorInducedDecompositionStabilizerInSL','U TensorInducedDecompositionStabilizerInSU',
  'S TensorInducedDecompositionStabilizerInSp']),
 (30,'11. Classical subgroups',[
  'L SymplecticNormalizerInSL','L UnitaryNormalizerInSL','L OrthogonalNormalizerInSL','S OrthogonalInSp'])]),
'HR':('2bdb0ebf6831069a50605161149aba27723a2c0f4e9ebc439e31d8e72d6dfcf1',[
 (10,'Table 1. Types of reducible',[
  'O OmegaStabilizerOfIsotropicSubspace','O OmegaStabilizerOfNonDegenerateSubspace odd',
  'O OmegaStabilizerOfNonDegenerateSubspace plus','O OmegaStabilizerOfNonDegenerateSubspace minus',
  'O OmegaStabilizerOfNonSingularVector']),
 (12,'Table 2. Types of imprimitive',[
  'O OmegaNonDegenerateImprimitives m>1','O OmegaNonDegenerateImprimitives m=1',
  'O OmegaIsotropicImprimitives','O OmegaNonIsometricImprimitives']),
 (14,'Table 3. Types of semilinear',[
  'O GammaLMeetOmega s-odd','O OrthogonalSemilinearOmega m-even',
  'O OrthogonalSemilinearOmega m-odd','O UnitarySemilinearOmega']),
 (18,'Table 4. Types of tensor product',[
  'O OrthogonalTensorProductStabilizerInOmega','O SymplecticTensorProductStabilizerInOmega']),
 (19,'Table 4.5.A',[
  'O SubfieldOmega ordinary','O SubfieldOmega square-plus','O SubfieldOmega square-minus']),
 (20,'Proposition 9.1',['O ExtraspecialNormalizerInOmega']),
 (22,'Table 5. Types of tensor induced',[
  'O OrthogonalEvenTensorInducedDecompositionStabilizerInOmega',
  'O SymplecticTensorInducedDecompositionStabilizerInOmega',
  'O OrthogonalOddTensorInducedDecompositionStabilizerInOmega'])])}

def index(sites,programs):
    index={};seen=set()
    for pdf,(pin,chapters) in HR.items():
        path=ROOT/'research'/(pdf+'.pdf')
        assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
        with pymupdf.open(path) as doc:
            for c,(page,anchor,items) in enumerate(chapters,1):
                assert anchor in ' '.join(doc[page-1].get_text().split()),anchor
                for i,item in enumerate(items,1):
                    g,ctor,*clause=item.split()
                    ids=[id for id,r in sites.items() if r['category']==c and r['type']==g and r['constructor']==ctor]
                    if not ids:
                        assert c==1 and g=='L' and ctor in ('flag','unequal-complements')
                        route='5,8. Both stabilize a proper nonzero subspace.'
                    else:route=sites[ids[0]]['sections']
                    seen.update(ids)
                    index[f'{pdf}/C{c}/{i}']=dict(page=page,clause=item,calls=ids,sections=route)
    assert seen==set(sites)
    # Inspect the whole parsed syntax, including branches unreachable on a
    # chosen field grid. Preserve loop ranges and both sides of each test.
    names=list(sites)
    found=Counter()
    def trace(x,path,fn):
        if isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id.startswith('emit'):
            slot=names[int(x.func.id[4:])-1]
            r=sites[slot];assert r['function']==fn
            r.update(local_path=path,arguments=[ast.unparse(a) for a in x.args])
            found[slot]+=1
        if isinstance(x,ast.If):
            cond=ast.unparse(x.test)
            for child in x.body:trace(child,path+[cond],fn)
            for child in x.orelse:trace(child,path+['not ('+cond+')'],fn)
        elif isinstance(x,ast.For):
            it='for '+ast.unparse(x.target)+' in '+ast.unparse(x.iter)
            for child in x.body:trace(child,path+[it],fn)
        else:
            for child in ast.iter_child_nodes(x):trace(child,path,fn)
    for fn,rec in programs.items():
        if fn!='D4C9':trace(ast.parse(rec['program']),[],fn)
    assert found==Counter(names)
    print('HR family clauses',len(index),'including the two linear flag/complement exclusions')
    return index

