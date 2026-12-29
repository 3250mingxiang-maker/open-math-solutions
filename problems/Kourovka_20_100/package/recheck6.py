"""Verify numeric dependencies of the paper proof, and replay small examples.
Use --examples for the longer deterministic illustrations from earlier rounds.
"""
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
import sys,runpy

def run(name,expected=None):
    if expected is None:expected=name
    buf=StringIO()
    with redirect_stdout(buf):
        runpy.run_path(name+'.py',run_name='__main__')
    actual=buf.getvalue().strip().splitlines()
    prior=Path(expected+'.log').read_text(encoding='utf-8-sig').strip().splitlines()
    assert actual==prior,(name,actual,prior)
    print('PASS',name,'matched',len(actual),'lines',flush=True)

def main():
    for name in ['check_core','thresholds4','bounds5','bounds6','convex6']:
        run(name)
    if '--examples' in sys.argv:
        for name in ['verify_absorb4','layers6','check_support','check_bridge']:
            run(name)
    print('PASS numeric dependencies'+(' and illustrative tests' if '--examples' in sys.argv else ''),flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
