"""Build the CPU checkers, test both outcomes and optionally regenerate the tables.
Use --full for all long-running upper searches in solution.md. No GPU is needed.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
import hashlib
import gzip
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from census import profile, run, check
from independent import check_witness, decompositions

BASE=Path(__file__).resolve().parent
LAST=323
GROWTH_HASH="b5f6e144569609f3f4cbda0f530cc43a2a8f2261361846e2c8a65f717b9aac33"


def call(cmd, **options):
    return subprocess.run([str(x) for x in cmd],cwd=BASE,text=True,check=True,**options)


def compile_one(src,exe,*opts):
    call([os.environ.get('CXX','g++'),'-std=c++20','-O3','-Wall','-Wextra',
          *opts,src,'-o',exe])


def python(script,*args):
    call([sys.executable,'-B',script,*args])


def guards():
    for script in sorted(BASE.glob('*.py')):
        p=subprocess.run([sys.executable,'-O','-B',str(script)],capture_output=True,text=True)
        assert p.returncode!=0 and 'RuntimeError: assertions required' in p.stderr,script
    print('Every Python entry point refuses optimized execution',flush=True)


def read(path):
    return list(map(json.loads,path.read_text().splitlines()))


def compare(fresh,original,strict):
    generated=read(fresh)
    baseline=read(original)
    assert len(generated)==len(baseline)
    for a,b in zip(generated,baseline,strict=True):
        if not strict:
            # The order of equal keys in std::sort can vary between libraries.
            # The exhaustive decision and verified witnesses must match.
            a.pop('trials',None)
            b.pop('trials',None)
        assert a==b,(a,b)
    print('Matched',original.name,len(generated),'records',flush=True)


def tests(target,reference):
    archived = {tuple(r['g']):r['maximum'] for r in read(BASE/'maxima.jsonl')}
    cases = negative = 0
    for n in range(6,49):
        for g in decompositions(n):
            d=archived[g]
            f=profile(n,d+1)
            for engine,policy,seed in [(target,1,7),(reference,0,53),(target,3,7),(reference,3,53)]:
                _,witness=run(g,f,engine,policy,seed)
                assert witness is None,(g,witness)
                if d>=3:
                    # Excluding the actual maximum must fail. The unsigned
                    # representatives may differ between implementations.
                    _,witness=run(g,profile(n,d),engine,policy,seed)
                    assert witness is not None and len(witness)==d,(g,witness)
                    check_witness(g,witness)
                    negative+=1
            cases+=1
    # Plant a bad lower-profile entry below the excluded final size.
    for engine,policy in ((target,1),(reference,1),(target,3),(reference,3)):
        f=profile(31,8)
        f[3]=8
        _,witness=run((31,),f,engine,policy)
        assert len(witness)==3 and check_witness((31,),witness)+1<=8
    print(cases,'small upper exclusions on both builds,',negative,
          'deliberately false exclusions and four damaged profiles rejected',flush=True)


def frontier_tests(target,reference):
    total=success=0
    for row in read(BASE/'maxima.jsonl'):
        n=row['n']
        if not 48<=n<=84:
            continue
        g=tuple(row['g'])
        d=row['maximum']
        for k in {max(10,d+1),max(10,d)}:
            for engine,policy,seed in [(target,5,7),(reference,5,53),(target,6,53),(reference,6,7)]:
                _,witness=run(g,profile(n,k),engine,policy,seed)
                assert (witness is None)==(k>d),(g,k,d,witness)
                if witness is not None:
                    assert len(witness)==k
                    check_witness(g,witness)
                    success+=1
                total+=1
    for k in (10,13,15):
        f=profile(101,k)
        f[3]=8
        for engine,policy in ((target,5),(reference,6)):
            _,w=run((101,),f,engine,policy)
            assert len(w)==3 and check_witness((101,),w)+1<=8
    print('Fixed-size tests included',total,'decisions,',success,'witnesses and six bad profiles detected',flush=True)


def kernels(engine):
    # Deliberately include all prime-power types and all intermediate sizes.
    # Orders below six are elementary and also directly enumerated.
    groups = trials = 0
    for n in range(6,129):
        k = isqrt(2*n-1)+1
        assert (k-1)**2 < 2*n <= k*k
        f = [0]+[j*j//2+int(j not in (4,7)) for j in range(1,k)]+[n]
        for group in decompositions(n):
            count,w = run(group,f,engine,3,7)
            assert w is None,(group,w)
            groups += 1
            trials += count
    assert groups == 241
    print('Kernel input through 128 verified:',groups,'groups and',trials,'trials',flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true')
    p.add_argument('--workers',type=int,default=1,
                   help='concurrent group decisions for the full census')
    p.add_argument('--strict-counts',action='store_true')
    p.add_argument('--direct',type=int,default=48)
    p.add_argument('--only-search',action='store_true',
                   help='skip the arithmetic and independent data checks in this invocation')
    p.add_argument('--portable',action='store_true',
                   help='use scalar shifts, also for the main run (slow)')
    args=p.parse_args()
    assert args.workers>0
    os.chdir(BASE)
    for env in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:
        os.environ[env]='2'
    guards()
    scratch=BASE/'.local'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as work:
        folder=Path(work)
        opts=['-DSCALAR'] if args.portable else ['-march=native']
        main_exe,ref_exe,binary_exe=(folder/key for key in ['search','ref','binary'])
        compile_one('search.cpp',main_exe,*opts)
        compile_one('search.cpp',ref_exe,'-DSCALAR')
        compile_one('binary.cpp',binary_exe)
        tests(main_exe,ref_exe)
        frontier_tests(main_exe,ref_exe)
        special=folder/'binary.jsonl'
        python('binary.py','--output',special,'--engine',binary_exe)
        compare(special,BASE/'binary.jsonl',args.strict_counts)
        if not args.only_search:
            python('independent.py','--last',LAST,'--direct',args.direct)
            python('projection.py')
            python('audit_projection.py')
            kernels(main_exe)
            python('audit_small.py')
            python('constants.py')
            compile_one('audit_growth.cpp',folder/'growth')
            cert=call([folder/'growth'],capture_output=True).stdout
            assert hashlib.sha256(cert.encode()).hexdigest()==GROWTH_HASH
            assert len(cert.split(','))==1001
            answer=call([sys.executable,'-B','growth.py'],capture_output=True).stdout
            print(answer.strip(),flush=True)
            assert GROWTH_HASH==answer.split()[-1]
            print('Independent growth implementations agree',flush=True)
            python('threshold.py')
            python('lift_checks.py')
            python('audit_descent.py')
            python('inventory.py')
            if args.full:
                python('audit_cubes.py')
                fresh=folder/'descent.json'
                python('descent.py','--output',fresh)
                assert fresh.read_bytes()==gzip.decompress((BASE/'descent.json.gz').read_bytes())
        if args.full:
            orders=folder/'orders.jsonl'
            maxima=folder/'maxima.jsonl'
            python('census.py','--first',1,'--last',LAST,'--output',orders,'--engine',main_exe,
                   '--workers',args.workers)
            compare(orders,BASE/'orders.jsonl',args.strict_counts)
            python('maxima.py','--data',orders,'--binary',special,'--engine',main_exe,'--output',maxima)
            compare(maxima,BASE/'maxima.jsonl',args.strict_counts)
            print('All searches replayed',flush=True)
        else:
            # Compare the small part byte for byte in the original policy.
            for row in read(BASE/'orders.jsonl'):
                if row['n']>48:
                    break
                rec=check(tuple(row['g']),main_exe,1,7)
                if not args.strict_counts:
                    row.pop('trials',None)
                    rec.pop('trials',None)
                assert rec==row
            print('Short replay passed. Use --full to re-run all upper searches.',flush=True)


if __name__=='__main__':
    main()
