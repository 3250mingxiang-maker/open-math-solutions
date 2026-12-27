"""Optional provenance check against a local Chevie.jl src/tbl directory.
Usage: python -B check_chevie.py PATH_TO_TBL
Read only the literal mathematical class data. No Julia code is executed.
Source: https://github.com/jmichel7/Chevie.jl/tree/master/src/tbl
Credit: The CHEVIE Team, including M. Geck, F. Luebeck and J. Michel.
"""
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
import ast,re,json,sys
base=Path(sys.argv[1])
db={}
for g in ['F4','E6','E7','E8','G2','3D4','2F4']:
    raw=(base/('weyl'+g.lower()+'.jl')).read_text(encoding='utf8')
    def extract(rx):
        i=re.search(rx,raw).end()-1
        depth=0
        for k in range(i,len(raw)):
            depth+=(raw[k]=='[')-(raw[k]==']')
            if depth==0:return ast.literal_eval(raw[i:k+1].replace('Int[]','[]'))
    w=extract(r':classwords[^\n]*?\bmap\(x->Replace\(x,\[0\]=>\[.*?\]\),\s*\[' if g in ('E7','E8','F4') else r':classwords\s*(?:=>|,)\s*\[')
    c=extract(r':classes\s*=>\s*\[')
    o=extract(r':orders\s*=>\s*\[')
    assert len(w)==len(o)==len(c)
    db[g]=list(zip(c,o,w))
assert __debug__
assert json.loads(Path(__file__).with_name('weyl.json').read_text(encoding='utf8'))==json.loads(json.dumps(db))
print('Verified',sum(map(len,db.values())),'CHEVIE class records from',len(db),'files.')
