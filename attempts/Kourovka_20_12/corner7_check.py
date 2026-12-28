"""Build the Round 7 theorems on the checked row_tests closure."""
from triad_check import get,build,root,here,sha
import re,sys
if not __debug__:raise RuntimeError('assertions required')
assert (root/'row_tests.olean').is_file()
for name in ['corner7','paths7','component7']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',get(name))
    path=here/(name+'.lean')
    key=root/(name+'.sha256')
    reuse=('--resume' in sys.argv and key.is_file() and key.read_text()==sha(path)
           and (root/(name+'.olean')).is_file() and (root/(name+'.log')).is_file())
    if not reuse:key.write_text('')
    build(here,name,reuse)
    key.write_text(sha(path))
    print((root/(name+'.log')).read_text(encoding='utf8'))


