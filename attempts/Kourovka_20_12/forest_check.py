from triad_check import get,build,root,here
import re,sys
if not __debug__:raise RuntimeError('assertions required')
src=get('support_overlap')
pick=(src[:src.index('theorem middle_domain')]+src[src.index('theorem first_domain_inv'):src.index('theorem shared_rows_bound')]
      +'#print axioms one_exit_coset\n#print axioms first_domain_inv\n'+src[src.index('end Kourovka'):]).replace('public import repeated_layers','public import row_tests')
p=root/'support_overlap.lean'
if '--resume' not in sys.argv or not p.is_file() or p.read_text(encoding='utf8')!=pick or not (root/'support_overlap.olean').exists():
    p.write_text(pick,encoding='utf8',newline='\n')
    build(root,'support_overlap')
assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',get('forest_growth')+pick)
build(here,'forest_growth')
print((root/'forest_growth.log').read_text(encoding='utf8'))
