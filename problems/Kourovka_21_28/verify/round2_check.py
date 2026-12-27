"""Offline driver. No GAP, CHEVIE or network calls are needed with the supplied data."""
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
from hashlib import sha256
import sys,os,subprocess,sympy
here=Path(__file__).resolve().parent
assert __debug__
digest=sha256((here/'weyl.json').read_text(encoding='utf8').strip().encode()).hexdigest()
env=dict(os.environ,TMP=str(here),TEMP=str(here),PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',PYTHONHASHSEED='0')
env.pop('PYTHONOPTIMIZE',None)
with (here/'round2-verification.txt').open('w',encoding='utf8') as out:
    print(sys.version,'SymPy',sympy.__version__,file=out)
    print('weyl.json trimmed SHA-256',digest,file=out)
    assert digest=='715591dc34a6eea5b383df9c35ee10fb19e3d9834b83497d9ca15fe7746e1bff'
    for script in ['round2_classical.py','round2_exceptional.py']:
        print('> python -B',script,file=out,flush=True)
        c=subprocess.run([sys.executable,'-B','-u',script],cwd=here,env=env,stdout=out,stderr=subprocess.STDOUT)
        print(script,'exit',c.returncode,flush=True)
        print('Exit',c.returncode,file=out,flush=True)
        if c.returncode:sys.exit(c.returncode)
    print('Round 2 numerical checks passed.',file=out)
print('Round 2 numerical checks passed. See round2-verification.txt.')
