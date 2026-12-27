"""Generate an integration check using the actual conjecture's import."""
from pathlib import Path

sources = ['Partial.lean', 'Transport.lean', 'Products.lean']
code = ['import FormalConjecturesUtil',
        '/-!\n# Kourovka 21.25\n\nCombined check of the partial results in the original import environment.\n-/']
for name in sources:
    lines = Path(name).read_text(encoding='utf8').splitlines()
    code.append('\n'.join(line.replace('/-!', '/-') for line in lines
                          if not line.startswith('import ')).strip())
Path('CheckAll.lean').write_text('\n\n'.join(code)+'\n',encoding='utf8')
