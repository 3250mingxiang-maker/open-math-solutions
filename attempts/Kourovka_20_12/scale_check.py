"""Run after the row_tests dependency closure from triad_check.py."""
from triad_check import get, build, root, here
import re,sys

if not __debug__: raise RuntimeError("assertions required")
def main():
    assert (root/'row_tests.olean').exists()
    for k in ('scaled_grid','signed_shifts','shift_layers','scaled_lift'):
        s=get(k)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',s)
        folder=here
        if k=='signed_shifts':
            assert s.count('public import peak_absorption')==1
            s=s.replace('public import peak_absorption','public import row_tests')
            assert '-- Beginning peak_absorption.lean' in (root/'row_tests.lean').read_text(encoding='utf8')
            (root/'signed_shifts.lean').write_text(s,encoding='utf8',newline='\n')
            folder=root
        p=folder/(k+'.lean')
        log=root/(k+'.log')
        stamp=root/(k+'.checked')
        from hashlib import sha256
        key=sha256(p.read_bytes()).hexdigest()
        reuse='--resume' in sys.argv and log.exists() and (root/(k+'.olean')).exists() and stamp.exists() and stamp.read_text()==key
        build(folder,k,reuse)
        stamp.write_text(key)
if __name__=='__main__':main()
