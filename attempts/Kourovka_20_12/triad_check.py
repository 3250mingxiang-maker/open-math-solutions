"""Recheck the row-conjugate result and the new three-row obstruction.
Join the import closure below row_tests into one compilation unit so that
loading Mathlib once suffices on this host. No declaration is replaced.
"""
from pathlib import Path
from subprocess import run
import re, sys, os, hashlib

if not __debug__: raise RuntimeError("assertions required")
here=Path(__file__).resolve().parent
root=here/'.work'/'triad'
root.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(root)+os.pathsep+os.environ['LEAN_PATH']
os.environ['TMP']=os.environ['TEMP']=str(root)
def get(n): return (here/(n+'.lean')).read_text(encoding='utf-8-sig')
seen={}
externals={'FormalConjecturesUtil'}
def visit(n):
    if n in seen or n in externals:return
    if n.startswith('Mathlib.'):
        externals.add(n)
        return
    content=get(n)
    for dep in re.findall(r'^(?:public )?import (\S+)',content,flags=re.M):
        visit(dep.strip('«»'))
    assert len(re.findall(r'^module$',content,re.M))==1,n
    assert content.count('@[expose] public section')==1,n
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',content),n
    seen[n]=re.sub(r'^(?:module|(?:public )?import \S+|@\[expose\] public section)$','',content,flags=re.M)
def build(folder,name,reuse=False):
    p=folder/(name+'.lean')
    log=root/(name+'.log')
    print('COMPILING',name,sha(p),flush=True)
    if not reuse:
        with log.open('wb') as f:
            s=run(['lean','-j1','-R',folder,'-o',root/(name+'.olean'),p],stdout=f,stderr=f)
    lines=log.read_text(encoding='utf-8',errors='replace').splitlines()
    if not reuse and s.returncode:
        print('\n'.join(t for t in lines if 'error' in t)[:2000],flush=True)
        print('\n'.join(lines[-12:])[-1200:],flush=True)
        raise RuntimeError((name,s.returncode))
    ax=[l for l in lines if 'axioms' in l]
    names=re.findall(r'^#print axioms (\S+)',p.read_text(encoding='utf-8-sig'),re.M)
    assert len(ax)==len(names)>0,(name,len(ax),len(names))
    for n,l in zip(names,ax):
        assert '.'+n+"'" in l and ('does not depend on any axioms' in l or
              ('depends on axioms: [' in l and l.endswith(']') and set(l.split('[')[-1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'})),l
    print('PASS',name,len(ax),'axiom lists',ax[-1],flush=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ref=Path('FormalConjectures/Kourovka/20_12.lean')
    assert ref.read_text(encoding='utf-8')==get('original')
    def target(t):return t[t.index('def HasUniqueNProd'):].split('\n\n')[0]
    assert target(get('original'))==target(get('partial'))
    print('Reference and ordered definition checked.',sha(ref),flush=True)
    visit('row_tests')
    s='module\n'+''.join('public import '+k+'\n' for k in sorted(externals))+'@[expose] public section\n'
    for n,txt in seen.items():s+='\n-- Beginning '+n+'.lean\nsection\n'+txt+'\nend\n'
    body=root/'row_tests.lean'
    print('Sources',len(seen),*seen,flush=True)
    reuse=('--resume' in sys.argv and body.is_file() and body.read_text(encoding='utf-8')==s
           and (root/'row_tests.olean').is_file() and (root/'row_tests.log').is_file())
    if not reuse:
        body.write_text(s,encoding='utf-8',newline='\n')
    build(root,'row_tests',reuse)
    for name in ('three_rows','cycle_rows'):
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',get(name))
        build(here,name)
if __name__=='__main__':main()

