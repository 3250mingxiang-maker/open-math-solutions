"""Rebuild the computational results. Run from this directory using python -B."""
import json
import subprocess
import sys
from pathlib import Path

def main():
    root=Path(__file__).resolve().parent
    if Path.cwd().resolve()!=root or not __debug__:
        raise RuntimeError('Run in the attempt directory with Python assertions enabled')
    programs=['extract_tables','explore','sieve','verify_bounds','families',
              'classical','two_levels','last_rows']
    with Path('verification.log').open('w',encoding='utf-8') as log:
        for prog in programs:
            command=[sys.executable,'-B',prog+'.py']
            print('python -B '+prog+'.py',flush=True)
            print('$ python -B '+prog+'.py',file=log,flush=True)
            subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,check=True)
            print('exit 0',file=log,flush=True)
        for output in ['tables','search','sieve','bounded','families','classical',
                       'two_levels','last_rows']:
            data=json.loads(Path(output+'.json').read_text(encoding='utf-8'))
            assert data
        print('All eight Python programs completed successfully.',file=log)
    print('All eight Python programs completed successfully.')

if __name__=='__main__':
    main()
