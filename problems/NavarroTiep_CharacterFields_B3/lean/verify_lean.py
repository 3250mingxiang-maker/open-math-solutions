"""Usage: python verify_lean.py PATH_TO_FORMAL_CONJECTURES NEW_OUTPUT_DIRECTORY"""
from pathlib import Path
import sys,hashlib,re,os,subprocess,json,difflib
if not __debug__ or len(sys.argv)!=3:
    raise SystemExit(__doc__)
package=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
official=repo/'FormalConjectures/Paper/NavarroTiepCharacterFieldsConjecture.lean'
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
env=os.environ.copy()
for key in ('MKL','OPENBLAS','NUMEXPR','OMP','LEAN','RAYON'): env[key+'_NUM_THREADS']='2'
env['OMP_THREAD_LIMIT']='2'
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def txt(f): return f.read_text(encoding='utf-8')
o=txt(official)
orig=package/'original.lean'
r=txt(package/'Reduction.lean')
assert o==txt(orig)
assert official.read_bytes().replace(b'\r\n',b'\n')==orig.read_bytes().replace(b'\r\n', b'\n')
def between(s,u,v): return s.split(u,1)[1].split(v,1)[0]
base=between(o,'@[expose] public section','/-- No abelian group')
assert '@[expose] public section'+base in r
goal=between(o, 'theorem navarro_tiep_character_fields_conjecture :', ' := by').strip()
lhs=between(r,'theorem b3_iff_escape :',' ↔').strip()
assert lhs=='('+goal+')'
(out/'official-v-Reduction.diff').write_text(''.join(difflib.unified_diff(o.splitlines(keepends=True),r.splitlines(keepends=True),fromfile=official.name,tofile='Reduction.lean')),encoding='utf-8')
result=dict(official=digest(official),original=digest(orig),raw_equal=orig.read_bytes()==official.read_bytes(),eol_normalized_equal=True,original_CRLF=orig.read_bytes().count(b'\r\n'),official_CRLF=official.read_bytes().count(b'\r\n'),literal_common_section=True,literal_goals_mod_parentheses=True,files={})
def run(arg,stem):
    c=['lake','env','lean','-j2',str(arg)]
    pr=subprocess.run(c,cwd=repo,env=env,capture_output=True)
    s=(pr.stdout+pr.stderr).decode('utf-8').replace('\r\n','\n')
    (out/(stem+'.log')).write_text(s,encoding='utf-8')
    print(stem,pr.returncode,flush=True)
    assert pr.returncode==0 and not re.search(r'(?i)\b(?:warning|error|sorryAx|sorry|Lean\.trustCompiler|Lean\.ofReduceBool)\b',s), s
    return s
result['version']=run('--version','version').strip()
assert '4.36.0' in result['version']
for n in ['Reduction','LocalCounts','TypeA']:
    f=package/(n+'.lean')
    s=txt(f)
    # These sources contain no nested block comments or string literals outside comments.
    code=re.sub(r'(?s)/-.*?-/|--[^\n]*',' ',s)
    assert '/-' not in code and '-/' not in code and '"' not in code
    forbidden=r'\b(?:sorry|admit|sorryAx|axiom|axioms|postulate|constant|opaque|native_decide|ofReduceBool|ofReduceNat|implemented_by|external|extern|trustCompiler|unsafe|partial|set_option|run_tac|run_cmd|elab|macro|syntax|initialize|include_str|eval|nonrec)\b|#(?!print axioms )'
    violations=re.findall(forbidden,code.replace('#print axioms ',' '))
    assert not violations,violations
    names=re.findall(r'(?m)^(?:theorem|lemma)\s+(\w+)',code)
    ns=re.search(r'(?m)^namespace (\S+)',code)[1]
    assert len(names)==len(set(names))
    instrumented=out/(n+'All.lean')
    instrumented.write_text(s+'\n'+'\n'.join('#print axioms '+ns+'.'+k for k in names)+'\n', encoding='utf-8')
    run(f,n)
    raw=(out/(n+'.log')).read_text(encoding='utf-8')
    assert raw and not re.search(r'(?i)\b(?:warning|error|sorryAx|sorry)\b',raw)
    complete=run(instrumented,n+'All')
    seen={}
    for theorem,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]",complete):
        ax=[x.strip() for x in axioms.split(',')]
        assert set(ax)<={'propext','Classical.choice','Quot.sound'}
        seen[theorem]=ax
    assert set(seen)=={ns+'.'+name for name in names}
    result['files'][n]=dict(sha256=digest(f),violations=violations,exit=0,appended_exit=0,theorems=len(seen),dependencies=seen)
    print(n,len(seen),flush=True)
result['total']=sum(i['theorems'] for i in result['files'].values())
assert result['total']==34
(out/'lean_summary.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS',result['total'])
