"""Rebuild the exact propagation suffix used in Section 140 on Windows or Linux."""
from pathlib import Path
from hashlib import sha256
from subprocess import run
import os, shutil, sys

if not __debug__:
    raise RuntimeError('assertions required')
from horn_replay import HERE

root = HERE / '.work' / 'suffix'
d = root / '72'
out = root / 'generated'
expected = {k:v for v,k in (line.split() for line in (HERE/'horn-hashes.txt').read_text().splitlines())}

def validate(p):
    name=p.relative_to(root).as_posix()
    payload=p.read_bytes()
    normalized=payload.replace(b'\r\n',b'\n')
    actual=sha256(normalized).hexdigest()
    if actual!=expected[name]:
        raise RuntimeError((name,actual,expected[name]))
    if normalized!=payload:
        p.write_bytes(normalized)
    print('MATCH',name,actual,flush=True)

def source(stage,*args):
    run([sys.executable,'-B',HERE/f'horn_{stage}.py',*args],check=True,cwd=HERE)
def main():
    if os.environ.get('PYTHONHASHSEED')!='0':raise ValueError('set PYTHONHASHSEED=0')
    d.mkdir(parents=True,exist_ok=True)
    if not (d/'formula.cnf').is_file():source('problem','72',d)
    for s in ['atoms.txt','formula.cnf']: validate(d/s)
    if not (d/'proof.lrat').is_file():
        solver=shutil.which('cadical')
        assert solver and run([solver,'--version'],capture_output=True,text=True).stdout.strip()=='2.1.2'
        with (d/'cadical.log').open('wb') as log:
            t=run([solver,'--plain','--lrat','--no-binary',d/'formula.cnf',d/'proof.lrat'],stdout=log,stderr=log)
        assert t.returncode==20, t.returncode
    validate(d/'proof.lrat')
    if not (d/'use.lrat').is_file():source('trim',d)
    for name in ('use.cnf','use.lrat'): validate(d/name)
    if not (out/'horn72_unsat.lean').is_file():source('pages','72',d,out)
    for p in ['db',*[f'p{k}' for k in range(25)],'unsat']:validate(out/f'horn72_{p}.lean')
    validate(out/'horn72_trace.list')
    print('PASS case 72 exact database and all propagation modules',flush=True)
if __name__=='__main__':main()
