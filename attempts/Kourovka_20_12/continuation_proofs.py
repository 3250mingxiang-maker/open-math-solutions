"""Collect the compiler output from the continuation's three Lean builds.

This is an audit of local build products. The build scripts invoke Lean.
The combined wrapper finish_435.lean needs the historical dependency DAG.
"""
if not __debug__: raise RuntimeError('assertions required')
from pathlib import Path
from hashlib import sha256
import re
from collections import Counter
from suffix_rebuild import HERE as h, out, root, expected

def read(p): return p.read_text(encoding='utf-8-sig')
def src(k): return read(h/(k+'.lean'))
def valid(line):
    if line.endswith('does not depend on any axioms'):return True
    return 'depends on axioms: [' in line and line.endswith(']') and set(
        line.split('[')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'}

def run():
    tri=h/'.work'/'triad'
    groups=[
        (root/'olean', [(out,'horn72_db'),*((out,f'horn72_p{n}') for n in range(21,25)),
                        (h,'suffix72'),(root/'light','exact_finish')]),
        (tri, [(h,k) for k in ('three_rows','cycle_rows','scaled_grid','scaled_lift')])]
    original=src('original')
    assert sha256(original.encode()).hexdigest()=='0cb5e786ceb4383bc18fc19c1ce887f4d46f388af1e853a0e1c3e0b266af3c3e'
    definition=lambda t:t[t.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert definition(original)==definition(src('partial'))
    exact=read(root/'light'/'exact_finish.lean')
    cut=src('case72').split('def Finish72 : Prop :=\n')[1].split('\n\n')[0].strip()
    assert cut==src('suffix72').split('theorem horn72Finish : ')[1].split(' := by')[0]
    assert 'def Finish72 : Prop :=\n  '+cut+'\n' in exact
    assert 'theorem finish72_complete : Finish72 := horn72Finish\n' in exact
    print('PASS exact target definition and Finish72 type')
    print('The following historical lines are from lean.log, not the isolated suffix build.')
    log=read(h/'lean.log').splitlines()
    for k in ('no_71','no_85','horn72Prefix','no_72_of_finish','ordered_435_of_finish','ordered_narrow_of_finish'):
        line,=[l for l in log if '.'+k+"'" in l]
        assert valid(line)
        print(line)
    seen=set()
    for objects,modules in groups:
        for base,k in modules:
            t=read(base/(k+'.lean'))
            assert (objects/(k+'.olean')).stat().st_size>0
            digest=sha256(t.encode()).hexdigest()
            if base==out:assert digest==expected['generated/'+k+'.lean']
            assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',t)
            ns=re.findall(r'^#print axioms (\S+)',t,re.M)
            lines=[l for l in read(objects/(k+'.log')).splitlines() if 'axioms' in l]
            assert ns and Counter(ns)==Counter(re.findall(r'^theorem (\S+)',t,re.M))
            print('MODULE',k,digest)
            for n,l in zip(ns,lines,strict=True):
                assert '.'+n+"'" in l and valid(l) and n not in seen
                print(l)
                seen.add(n)
    assert {'finish72_complete','three_rows_cycle','grid_exists','supports_of_scaled'}<=seen
    print('PASS',len(seen),'axiom outputs in the listed modules')
if __name__=='__main__':run()
