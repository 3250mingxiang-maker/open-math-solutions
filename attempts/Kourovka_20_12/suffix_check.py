"""Standalone build for the exact remaining propagation proposition of case 72.
Invoke through lake env python from the reference project. All output is local.
"""
from pathlib import Path
import os,sys,subprocess,time,re
from hashlib import sha256
from suffix_rebuild import root, out, validate, HERE

if not __debug__: raise RuntimeError('assertions required')
build=root/'olean'
build.mkdir(parents=True,exist_ok=True)
src=root/'light'
src.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH']=str(build)+os.pathsep+os.environ.get('LEAN_PATH','')
os.environ['LEAN_NUM_THREADS']='1'
os.environ['TMP']=os.environ['TEMP']=str(build)
ref=Path('FormalConjectures/Kourovka/20_12.lean')
assert ref.read_bytes()==(HERE/'original.lean').read_bytes().replace(b'\r\n',b'\n')
print('Original matched after CRLF normalization',sha256(ref.read_bytes()).hexdigest(),flush=True)
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
# None of the five purely logical files refers to a finite product or group.
# Omit the unrelated group development from this isolated check.
logic=(HERE/'masklogic.lean').read_text(encoding='utf-8-sig')
assert logic.count('public import packing')==1
(src/'masklogic.lean').write_text(logic.replace('public import packing','public import FormalConjecturesUtil'),encoding='utf-8')
def compile_one(base, name):
    path=base/(name+'.lean')
    obj=build/(name+'.olean')
    log=build/(name+'.log')
    if not (obj.exists() and log.exists() and '--resume' in sys.argv):
        print('Starting',name,time.strftime('%Y-%m-%d %H:%M:%S'),flush=True)
        t=time.monotonic()
        with log.open('wb') as f:
            r=subprocess.run(['lean','-j1','-R',base,'-o',obj,path],stdout=f,stderr=subprocess.STDOUT)
        if r.returncode:
            print(log.read_text(encoding='utf-8',errors='replace')[-1700:],flush=True)
            raise RuntimeError((name,r.returncode))
        print('Finished',name,round(time.monotonic()-t,2),'s',flush=True)
    expected=re.findall(r'^#print axioms (\S+)',path.read_text(encoding='utf-8-sig'),re.M)
    lines=log.read_text(encoding='utf-8-sig').splitlines()
    assert expected and len(lines)==len(expected),(name,len(lines),len(expected),lines[-2:])
    for line,n in zip(lines,expected):
        assert '.'+n+"'" in line and ('does not depend on any axioms' in line or
            ('depends on axioms: [' in line and line.endswith(']') and set(line.split('[')[-1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'})),line
    print('AXIOMS',name,len(lines),lines[-1],flush=True)
    return len(lines)

def main():
    n=compile_one(src,'masklogic')
    for key in ['maskresolve','maskpages','rup_rules','rup_store']: n+=compile_one(HERE,key)
    for key in ['horn72_db','horn72_p21','horn72_p22','horn72_p23','horn72_p24']:
        validate(out/(key+'.lean'))
        n+=compile_one(out,key)
    n+=compile_one(HERE,'suffix72')
    # Reuse the literal definition and application from the full graph.
    # The small build checks this application without the 21 prefix modules.
    case=(HERE/'case72.lean').read_text(encoding='utf-8')
    cut=case[case.index('def Finish72 : Prop :='):].split('\n\n')[0]
    bridge=(HERE/'finish_435.lean').read_text(encoding='utf-8')
    bound=bridge[bridge.index('theorem finish72_complete'):].split('\n\n')[0]
    suffix=(HERE/'suffix72.lean').read_text(encoding='utf-8')
    assert cut.split(':=\n  ')[1]==suffix.split('theorem horn72Finish : ')[1].split(' := by')[0]
    (src/'exact_finish.lean').write_text(
        'module\npublic import suffix72\n@[expose] public section\nnamespace Kourovka.«20.12»\n'+
        cut+'\n\n'+bound+'\n#print axioms finish72_complete\nend Kourovka.«20.12»\n',
        encoding='utf-8',newline='\n')
    n+=compile_one(src,'exact_finish')
    print('PASS: case 72 suffix, 28210 lines,',n,'axiom lists',flush=True)
if __name__=='__main__':main()

