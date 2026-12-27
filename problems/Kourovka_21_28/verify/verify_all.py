"""Offline, serial replay. Each stage has a new interpreter and a fresh log."""
if not __debug__:
    raise RuntimeError("Enable assertions")
import os, subprocess, sys, json, hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
env=dict(os.environ,PYTHONHASHSEED="0",PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1",
         OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",OMP_NUM_THREADS="1",
         NUMEXPR_NUM_THREADS="1",TMP=str(here),TEMP=str(here))
base=['check_chevie.py research','reproduce.py','round2_check.py','weyl_classes.py',
      'roots_audit.py','exceptional_audit.py','independent_audit.py']
inventory=['verify_classical_inventory.py','verify_exceptional_inventory.py']
def guards():
    result={}
    for file in sorted(here.glob('*.py')):
        proc=subprocess.run([sys.executable,'-B','-O',file.name],cwd=here,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',timeout=15)
        last=proc.stdout.strip().splitlines()[-1]
        assert proc.returncode and last.startswith('RuntimeError:') and 'assertion' in last.lower(),(file,last)
        result[file.name]={'optimized_exit':proc.returncode,'diagnostic':last,
                           'sha256':hashlib.sha256(file.read_bytes()).hexdigest()}
    (here/'logs').mkdir(exist_ok=True)
    (here/'logs'/'guards.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print('Rejected optimized execution for all',len(result),'Python files',flush=True)
def run(stages,name):
    folder=here/'logs'
    folder.mkdir(exist_ok=True)
    log=folder/(name+'.json')
    result=[]
    log.write_text("[]\n")
    for item in stages:
        program,*args=item.split()
        print('Running',item,flush=True)
        target=folder/(Path(program).stem+'.txt')
        with target.open('w',encoding='utf8') as out:
            ret=subprocess.run([sys.executable,'-B','-u',program,*args],env=env,cwd=here,
                               stdout=out,stderr=subprocess.STDOUT)
        print('Exit',ret.returncode,flush=True)
        result.append(dict(stage=item,exit=ret.returncode,
                           program_sha256=hashlib.sha256((here/program).read_bytes()).hexdigest(),
                           log_sha256=hashlib.sha256(target.read_bytes()).hexdigest()))
        log.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
        if ret.returncode:
            raise SystemExit(target.read_text(encoding='utf8')[-1600:])
if __name__=='__main__':
    assert sys.argv[1:] in ([],['--base'],['--inventory'])
    guards()
    if '--inventory' not in sys.argv:run(base,'base')
    if '--base' not in sys.argv:run(inventory,'inventory')

