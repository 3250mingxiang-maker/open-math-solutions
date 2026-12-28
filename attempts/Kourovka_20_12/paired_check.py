"""Build the Round 4 theorems on the checked row_tests closure."""
from triad_check import get,build,root,here
import re
if not __debug__:raise RuntimeError('assertions required')
name='paired_columns'
assert (root/'row_tests.olean').is_file()
assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',get(name))
build(here,name)
print((root/(name+'.log')).read_text(encoding='utf8'))
