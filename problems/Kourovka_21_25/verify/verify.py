"""Replay in isolation. See verification.md for the two independent stages."""
from pathlib import Path
import argparse, hashlib, json, os, platform, re, shutil, subprocess, sys, tempfile, time
if not __debug__: raise RuntimeError("Assertions must be enabled")
base=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('repo',type=Path,nargs='?',default=base.parents[2]/'datasets/formal-conjectures')
ap.add_argument('logs',type=Path,nargs='?',default=base.parent/'logs')
ap.add_argument('--stage',choices=['core','sources','all'],default='all')
cfg=ap.parse_args()
repo,logs=cfg.repo.resolve(),cfg.logs.resolve()
assert not logs.is_relative_to(base)
env=dict(os.environ,PYTHONUTF8='1',PYTHONOPTIMIZE='0',LEAN_NUM_THREADS='2',
    OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',RAYON_NUM_THREADS='2',
    NUMEXPR_NUM_THREADS='1',BLIS_NUM_THREADS='1')
jobs=['large:large_search.py verify large.jsonl --jobs 2','orthogonal:orthogonal_search.py verify orthogonal.jsonl --jobs 2','binary_full:binary_full.py','grid:explore.py verify grid.jsonl','matrix:matrix_cert.py verify','coverage:coverage.py','rank7:rank7_binary.py verify']+[f'{i}:{i}.py' for i in 'audit binary_audit class_products e_check e_roots f4_check g2_check triality ree4 low_rank small_degrees independent_audit independent3 small_counts enumerate_small'.split()]
leanfiles=['CheckAll','Round2','Partial','Products','Transport','AuditCore','Audit3','RankOne']
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def save(f,x): (logs/f).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n',encoding='utf8')
def launch(spec):
    label,cmd=spec.split(':',1)
    lean=label.startswith('lean_')
    args=(['lake','env','lean','-j2',str(work/cmd) if cmd!='--version' else cmd]) if lean else [sys.executable,'-B',*cmd.split()]
    started=time.monotonic()
    log=logs/(label+'.txt')
    with log.open('wb') as output:
        proc=subprocess.run(args,cwd=repo if lean else work,env=env,stdout=output,stderr=subprocess.STDOUT)
    result=dict(name=label,command=('lake env lean -j2 ' if lean else 'python -B ')+cmd,exit=proc.returncode,seconds=round(time.monotonic()-started,2),log_sha256=digest(log))
    print(label,proc.returncode,result['seconds'],flush=True)
    results.append(result)
    save(stage+'_runs.json',results)
    if proc.returncode: print(log.read_text('utf8',errors='replace')[-1200:],flush=True)
def validate_lean():
    assert 'version 4.36.0,' in (logs/'lean_version.txt').read_text()
    names={}
    for label in leanfiles:
        data=(logs/('lean_'+label+'.txt')).read_text(encoding='utf8').splitlines()
        pattern=r"'([^']+)' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]"
        assert data and all(re.fullmatch(pattern,line) for line in data),(label,data)
        names[label]=[re.fullmatch(pattern,line)[1] for line in data]
        assert len(set(names[label]))==len(names[label])
        source=(work/(label+'.lean')).read_text(encoding='utf8')
        assert re.findall(r'^#print axioms (\S+)',source,re.M)==names[label]
        assert not re.search(r'\b(sorry|admit|native_decide)\b|^axiom\s',source,re.M)
    assert set(names['CheckAll'])==set(names['Partial']+names['Transport']+names['Products'])
    assert [len(names[i]) for i in leanfiles]==[15,9,9,3,3,2,3,5]
    assert len(set(sum(names.values(),[])))==32
    save('axioms.json',names)
if __name__=='__main__':
    logs.mkdir(parents=True,exist_ok=True)
    for stage in (['core','sources'] if cfg.stage=='all' else [cfg.stage]):
        results=[]
        if stage=='core':
            assert (repo/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0'
            import numpy,sympy
            print(platform.platform(),sys.version,'numpy',numpy.__version__,'sympy',sympy.__version__,flush=True)
        with tempfile.TemporaryDirectory(dir=logs,prefix='recheck-') as directory:
            work=Path(directory)/'files'
            shutil.copytree(base,work,ignore=shutil.ignore_patterns('__pycache__','*.pyc'))
            inputs={i.relative_to(work).as_posix():digest(i) for i in work.rglob('*') if i.is_file() and (stage=='sources' or (i.suffix!='.md' and i.name!='verify_bhrd_atlas.py' and 'sources' not in i.relative_to(work).parts))}
            save(stage+'_inputs.json',inputs)
            if stage=='core':
                assert sorted(p.stem for p in work.glob('*.lean'))==sorted(leanfiles)
                launch('lean_version:--version')
                launch('combine:combine.py')
                assert (work/'CheckAll.lean').read_text(encoding='utf8')==(base/'CheckAll.lean').read_text(encoding='utf8')
                for label in leanfiles:launch('lean_'+label+':'+label+'.lean')
                for spec in jobs:launch(spec)
                assert (work/'counts.jsonl').read_text()==(base/'counts.jsonl').read_text()
                validate_lean()
            else:
                launch('sources:verify_bhrd_atlas.py')
            assert all(item['exit']==0 for item in results),[item for item in results if item['exit']]
            assert all(digest(base/k)==v for k,v in inputs.items())
        print('PASS',stage,len(results),'jobs',flush=True)
