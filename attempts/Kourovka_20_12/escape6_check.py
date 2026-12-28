"""Build the Round 6 theorems on the checked row_tests closure."""
from triad_check import get,build,root,here
import re,sys
if not __debug__:raise RuntimeError('assertions required')
assert (root/'row_tests.olean').is_file()
for name in ('escape6','diameter6'):
    if '--diameter-only' in sys.argv and name=='escape6':continue
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',get(name))
    build(here,name)
    print((root/(name+'.log')).read_text(encoding='utf8'))
