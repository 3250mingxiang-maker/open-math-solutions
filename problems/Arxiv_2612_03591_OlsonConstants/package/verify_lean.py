"""Compile the submitted partial proofs with Lean 4.36.0, checking all theorem reports.
The supplied open problem statement is stored separately as a text reference.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import re
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
def project_root():
    if os.environ.get("FORMAL_CONJECTURES"):
        return Path(os.environ["FORMAL_CONJECTURES"]).expanduser().resolve()
    for path in (Path.cwd(), BASE, *BASE.parents):
        for candidate in (path, path / "datasets" / "formal-conjectures", path / "formal-conjectures"):
            if (candidate / "FormalConjectures/Arxiv/2612.03591/OlsonConstants.lean").is_file():
                return candidate.resolve()
    raise FileNotFoundError("Set FORMAL_CONJECTURES to an official checkout with built dependencies.")
PROJECT = project_root()
def canonical(path):
    return path.read_bytes().replace(b'\r\n',b'\n')

SOURCE = PROJECT/'FormalConjectures/Arxiv/2612.03591/OlsonConstants.lean'
DIGEST = '0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f'
FILES = ['Partial','Reduction','Support','Cover','Capacity','Deletion','Grid','SignedGrid','PolynomialBound',
         'FieldOlson','Transfer','GridShift','OrdinaryGrid','Restricted','ProjectedRow','Moment','Autocorrelation',
         'Spectrum','Layers','Word','Step','Atom','Cosets','Directions','OneStep','Protect','Ambient',
         'Bridge','Formula','Profile','Triple','ManyRows','RowCost','SignBalance','ParityGrid','ParityOlson',
         'SmallParity','OddInterpolation','EvenFibres','FourthSquare','KernelCount','Fourth','Residual',
         'RankThree','Split','Augment','History','Height','Cube','Slack','Schedule','Sine','Phase','Pairs',
         'Normalize','LiftWords','Signal','LiftCount','Interval','Restore','Stage','Recover','Fill','Endpoints',
         'Extend','Level','Seed','Omissions','Occupied','RowSum','Exceptional','Warm','Rough','Rate',
         'Relief','Delay','Uniform','Leading','Mask','Traverse','Radix','Factors','SmallOrder','Eighteen',
         'TwentyFour','TwentySeven','ThirtyOne','Initial','Spread','Panel','Block','Sweep','Packed','AllTwo',
         'CheckAll','Shortcuts','Batch32','Batch33','Batch35','Batch36','Batch40','Batch42','Batch45',
         'FiniteCut','Conclusion','Launch','Accelerate','Guard','Prune','StopPoint','Window','Orient',
         'EndFacts','Saturated','Settlement','Tariff','Ledger','Ramp','FifthSchedule','FifthSupport',
         'SmallValues','Headroom','Geometry','Fee','ReturnPath','Infinite','Deficit','Reference','Expense',
         'Bands','Collisions','Crossing','BandSize','Ordered','Refinement','FullRows','Mirror','ZeroHeight',
         'LastWidth','RowSeeds','Allowances','KernelCost','Admissible','Terminal','Middle','Narrower',
         'Overhead','Itinerary','Terrain','BackCost','Strip','Rectangle','OffDiagonal','BlockCover','Reserve',
         'Halves','Tall','Starters','SlotReserve','Distances','Choices','FourChoices','Intermediate',
         'KernelChoice','Attained','Deficiency','SameLevel','Shallow','AllSeeds','Cylinder','DoubleLifts',
         'MixedWords','LiftSlope','Rolled','AxesGroup','AxisSigns','AxisGrowth','Shape','Radius','LayerSums',
         'Mass','FourierTests','TwoRanges','Progressions','Travel','LocalSeed','Buffer','Cutover','LargeOrder',
         'LongRate','RangeStep','RangeCheck','RangeExtend','RangeData','Border','Hold','Anchors','Coarse',
         'Opening','FirstLeg','SecondLeg','QuietSide','ShortStop','Rescale','EarlyCharge','WholeInterval',
         'DownTo','SizeCut','Reach','ShortReach','StartingFibre','EqualPairs','LevelSeed','RowPairing',
         'PairSeeds','Blocks','Columns','Layout','RouteEnd','BandPlan','SparePairs','Sliced','Depth',
         'TripleSpace','Triples','RevisedEnd','Trapezoid','VariableRate','Improve','SplitRate','Baseline',
         'FasterBalls','Rate1225','Rate1200','Rate1155','Rate1100','Rate1020','Pace','Flexible','Landings',
         'Closer','TrimFibre','TwoLargest','Crossed','Patterns','Fifteen','Ceiling','TrialCurve','Curb',
         'TrialRun','CurveLower','Sixteen','MorePairs','Several','Price','LastTest','FlexibleCuts','PairTighten',
         'TripleTighten','RefineEnd','PackTests','WideSeeds','ChooseBand','GroundChoice','CheckingPacks',
         'PackSeed','PaidRoute','PatternReserve','Thicken','Climb','Combined','SplitTable','SplitSeed',
         'FullTests','FullTable','FullSeed','Near','Acceleration','Excursion','BySteps','Reduced','ScaleRates',
         'RateChain','DensityWindows','RatePremises','FirstRates','SizeRates','Descent209','Further',
         'NextRates','FurtherSlope','BroadLift','Descent187','Broader','SplitRates','Descent166','SplitProof',
         'SeparateCost','HoleCount','Upgrade','RegularTests','Trail','LinearTrail','Available','RegularTable',
         'TrailTest','DoubleRates','LongerSlope','LongerLift','EarlyGrowth','TallStops','Descent147',
         'JointProof','ThinDoubles','FirstLifts','FourthLift','UniformSlope','UniformAxis','BroadResponse',
         'PrefixCap','ThinSeed','RoundedRows','Matching','Exchange','HitShare','MeanShare','PairPalette',
         'PairSelection','InternalSums','JoinFibres','VariableWidth','ShiftExtend','RowRange','MovingRows',
         'GrowWidth','ExpandWidth','ShiftedSeed','TwoMoving','ThirdRow','ThreeHeights','CrossedAt','RoundedSeed',
         'RoundedPattern','RoundedSeries','Adjacent','Reserved','SparsePair','RadiusRun','HeadStart',
         'TripleEdge','EarlyRun','OneMoving','InitialChoice','ParityCost','LastRows','NextInterval','Rebuild',
         'StripPlan','StripLimit','RateQuote','BinaryCosets','KeepFixed','FixedBound','Columns1','Columns2',
         'Columns4','Columns7','Columns12','Columns22','Columns39','Columns80','Columns147','StripGrid',
         'FirstStrip','RoomLeft','RestoreStrip','PriceStep','FollowPath','OrderSplit','KeepOrder','Program',
         'SharpRange','Quotations0','Quotations4','Quotations8','Quotations12','Quotations16','QuoteBook',
         'Schedule0','Schedule1','Schedule2','Schedule3','Schedule4','Schedule5','Schedule6','ScheduleBook',
         'Renumber','TileCounter','Population','Viable','RowSearch','PairCheck','LabelEquiv','LabelBounds',
         'Third','Segments','ClosedChunks','Orbit2x2x3x4','Orbit2x3x8','Orbit3x4x4','Orbit3x16','Order48',
         'Orbit7x7','Orbit49','Order49','Orbit2x5x5','Orbit2x25','Order50','Orbit3x17','Order51','Orbit2x3x3x3',
         'Orbit2x3x9','Orbit2x27','Order54','Orbit5x11','Order55','ChangeDigits','Frame','FrameArithmetic',
         'Stripes','ReadFrame','DoubleLane','PackedState','BlockUpdate','DualBranch','SelectBranch','MarkedBlocks',
         'JoinBlocks','Slide','ByteProduct','ParallelCount','BlockLimits','KeepSlot','Stamp','Compact',
         'VectorSearch','EncodeState','BatchRoute','PartitionTree','TreeCoverage','GuidedThird','TreeChecks',
         'GuideSlices','Orbit2x4x7','Orbit7x8','Order56','Orbit2x2x3x5','Orbit3x4x5','Order60','Orbit3x3x7',
         'Orbit7x9','Order63','ExtendCut','SharpProof','PowerLabels','Orbit2x2x16','Orbit2x32','Orbit4x16',
         'Orbit8x8','Orbit64','Order64','Orbit5x13','Order65','Orbit2x3x11','Order66','Through69','RegularOrders',
         'Orbit2x5x7','Order70','Orbit2x2x2x3x3','Orbit2x2x2x9','Orbit2x3x3x4','Orbit2x4x9','Orbit3x3x8',
         'Orbit8x9','Order72','Orbit3x5x5','Orbit3x25','Order75','Orbit7x11','Order77','Orbit2x3x13',
         'Order78','Through79','FiniteInputs','IsolatedShare','StrictHits','MissingPartner','RichPairs',
         'StrongInternal','Orbit2x2x2x2x5','Orbit2x2x4x5','Orbit2x5x8','Orbit4x4x5','Distinguished','MarkedBand',
         'JoinBands','CosetCoordinates','OrdinaryBand','KernelBand','OrientRows','PrimeFibre','PartitionRows',
         'RowSums','ChooseSigns','CountRows','RowProfile','NearFive','FifthInequality','FiveArithmetic',
         'FiveRows','QuotientFive','SevenCells','Recentering','ThreeSevenths','SevenSquares','SevenArithmetic',
         'SevenRows','QuotientSeven','DoubleQuotient']
STANDARD = {'propext','Classical.choice','Quot.sound'}


def command(args, env):
    p = run(args, cwd=PROJECT, env=env, stdout=PIPE, stderr=STDOUT, text=True, encoding='utf-8')
    if p.returncode:
        raise RuntimeError((args,p.returncode,p.stdout))
    return p.stdout.strip()


def check(source, output):
    # These files have no nested block comments. Strip their comments so the
    # source inventory refers only to actual declarations and requests.
    text = re.sub(r'/-.*?-/', '', source, flags=re.S)
    text = re.sub(r'--.*', '', text)
    assert not re.search(r'\b(sorryAx|sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|elab|macro|initialize|run_cmd|run_tac|setEnv|addDecl|ofReduceBool|ofReduceNat|skipKernelTC)\b',text)
    names = re.findall(r'^(?:private )?(?:theorem|lemma) ([\w.]+)',text,flags=re.M)
    requested = re.findall(r'^#print axioms ([\w.]+)$',text,flags=re.M)
    assert names and len(names)==len(set(names))
    assert all('.' not in x or x in requested for x in names)
    assert Counter(x.split('.')[-1] for x in names)==Counter(x.split('.')[-1] for x in requested)
    lines = re.sub(r',\n +', ', ', output).splitlines()
    assert len(lines)==len(names), output
    for line, short in zip(lines,requested,strict=True):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
        assert m and m[1].endswith('.'+short), (line,short)
        assert 'Arxiv.«2612.03591».' in m[1]
        dependencies = set(m[2].split(', ')) if m[2] else set()
        assert dependencies <= STANDARD, line
    return len(lines)


def audit_log():
    """Check saved hashes and axiom reports without running Lean."""
    header, *blocks, footer = (BASE/'lean.log').read_text(encoding='utf-8').strip().split('\n\n')
    assert 'version 4.36.0,' in header
    assert 'OlsonConstants.lean SHA-256 '+DIGEST in header.splitlines()
    count = 0
    for name, block in zip(FILES, blocks, strict=True):
        path = BASE/(name+'.lean')
        provenance, stamp, *report = block.splitlines()
        if provenance.startswith('lake env lean -j2 '):
            assert provenance.endswith('/'+path.name+'"')
            assert report.pop() == 'exit 0'
        else:
            assert provenance == 'Individual run of lake env lean -j2 on '+path.name
        assert stamp == path.name+' SHA-256 '+sha256(canonical(path)).hexdigest(), name
        count += check(path.read_text(encoding='utf-8'), '\n'.join(report))
    assert count == 2274
    assert footer == str(count)+' theorem reports verified. Only standard axioms.'
    print('Audited saved reports for',len(FILES),'modules.',footer)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit-log', action='store_true',
                        help='check hashes and saved reports without recompiling')
    args = parser.parse_args()
    references = set()
    submitted = {p.name for p in BASE.glob('*.lean')} - references
    assert len(FILES) == len(set(FILES)) == 530
    assert submitted == {name+'.lean' for name in FILES}
    source = canonical(SOURCE)
    assert sha256(source).hexdigest() == DIGEST
    assert source == canonical(BASE/'specification/OlsonConstants.lean.txt')
    api = source.decode().split('def IsZeroSumFree',1)[1].split('/-- The empty',1)[0]
    assert 'def IsZeroSumFree'+api in (BASE/'Partial.lean').read_text(encoding='utf-8')
    partial = (BASE/'FiniteInputs.lean').read_text(encoding='utf-8')
    for tag in ['erdos_olson_threshold', 'subocz_conjecture']:
        tail = source.decode().split('theorem '+tag+' :')[1].split(' := by')[0]
        assert tail in partial.split('theorem conditional_'+tag+' ')[1].split(' := by')[0]
    seen = set()
    for name in FILES:
        text = (BASE/(name+'.lean')).read_text(encoding='utf-8')
        for dep in re.findall(r'^(?:public )?import ([\w.]+)',text,re.M):
            assert dep in seen or dep.split('.')[0] in {'Mathlib','FormalConjecturesUtil','Batteries','Lean','Std'}, (name,dep)
        seen.add(name)
    if args.audit_log:
        return audit_log()
    env = os.environ.copy()
    for var in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS',
                'NUMEXPR_NUM_THREADS','LEAN_NUM_THREADS']:
        env[var]='2'
    env['LAKE_JOBS']='2'
    scratch = BASE/'.local'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as cache:
        env['LEAN_PATH'] = cache
        ver = command(['lake','env','lean','--version'],env)
        assert 'version 4.36.0,' in ver, ver
        log = [ver,
               'formal-conjectures '+command(['git','rev-parse','HEAD'],env),
               'mathlib '+command(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],env),
               'OlsonConstants.lean SHA-256 '+DIGEST,
               'The following files prove partial results. Neither universal statement is fully formalized.']
        count = 0
        stamps = {}
        progress = Path(cache)/'audit.txt'
        for name in FILES:
            path = BASE/(name+'.lean')
            args = ['lake','env','lean','-j2','-R',str(BASE),'-o',
                    str(Path(cache)/(name+'.olean')),str(path)]
            stamp = stamps[path] = sha256(canonical(path)).hexdigest()
            print('Checking',path.name,flush=True)
            raw = command(args,env)
            assert sha256(canonical(path)).hexdigest()==stamp
            count += check(path.read_text(encoding='utf-8'),raw)
            log += ['','lake env lean -j2 -R "$here" -o "$build/'+name+'.olean" "$here/'+path.name+'"',
                    path.name+' SHA-256 '+stamp, raw, 'exit 0']
            progress.write_text('\n'.join(log)+'\n',encoding='utf-8')
        assert all(sha256(canonical(path)).hexdigest()==stamp for path,stamp in stamps.items())
        assert count == 2274
        log += ['',str(count)+' theorem reports verified. Only standard axioms.']
        progress.write_text('\n'.join(log)+'\n',encoding='utf-8')
        progress.replace(BASE/'lean.log')
        print(log[-1])


if __name__ == '__main__':
    main()
