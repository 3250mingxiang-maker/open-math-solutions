"""Post-replay integrity and in-memory omission tests. Run after both replays."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from pathlib import Path
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
home=Path(__file__).resolve().parent
p=home/'patched'
from fractions import Fraction
import re,sys,json,hashlib
p=p.resolve()
orig=(home/'../../datasets/formal-conjectures/FormalConjectures/Kourovka/21_28.lean').resolve()
sys.path.insert(0,str(p))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
result={}
for k in ['base','inventory']:
 stages=json.loads((p/'logs'/(k+'.json')).read_text())
 assert len(stages)=={'base':7,'inventory':2}[k]
 for row in stages:
  file=p/row['stage'].split()[0]
  assert row['exit']==0 and sha(file)==row['program_sha256']
  assert sha(p/'logs'/(file.stem+'.txt'))==row['log_sha256']
 result[k]=[s['stage'] for s in stages]
for f,count in [('verification.txt',11),('round2-verification.txt',2)]:
 s=(p/f).read_text();assert re.findall(r'^Exit (\d+)',s,flags=re.M)==['0']*count
result['inner_programs_passed']=13
guard=json.loads((p/'logs/guards.json').read_text())
assert set(guard)=={f.name for f in p.glob('*.py')}
for k,item in guard.items():assert item['optimized_exit']!=0 and sha(p/k)==item['sha256']
result['guarded_modules']=len(guard)
log=(p/'lean.log').read_text()
assert log.startswith('Lean (version 4.36.0,') and log.count('Exit 0')==2
main=log.split('Exit 0')[0]
assert main.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==7 and main.count('depends on axioms:')==7
assert orig.read_text()==(p/'research/problem.lean.txt').read_text()
result['reduction_axiom_checks']=7
bridge=log.split('Exit 0')[1]
assert bridge.count('depends on axioms:')==6
assert bridge.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==5
assert bridge.count(".avoid_of_power' depends on axioms: [propext, Quot.sound]")==1
for filename in ('Reduction.lean','TorusBridge.lean'):
 assert not re.search(r'\b(sorry|admit|sorryAx)\b|^\s*(axiom|opaque)\b',(p/filename).read_text(encoding='utf8'),re.M)
result['torus_bridge_axiom_checks']=6
cl=json.loads((p/'classical_inventory.json').read_text())
ex=json.loads((p/'exceptional_inventory.json').read_text())
assert (len(cl['HR']),len(cl['sites']),len(cl['triality']),len(cl['bounds']))==(59,89,108,281)
assert len(ex)==1026 and sum('columns' in r for r in ex.values())==182
assert sum('bound' in r for r in ex.values())==1000 and sum(r['method']=='outer novelty only' for r in ex.values())==26
assert all(Fraction(r['bound'])>=Fraction(89,325) for r in ex.values() if 'bound' in r)
assert all(r['bound_range'] for r in ex.values() if 'bound' in r)
assert ex['C7/7']['bound']==ex['C8/5']['bound']=='563/2040'
assert ex['C8/5']['bound_range']=='q>=3' and ex['C1/1']['bound_range']=='q=2'
assert ex['BHR8.30/7']['bound_range']=='q=4' and ex['BHR8.30/1']['bound_range']=='q>=7'
result['classical_inventory_sha256']=sha(p/'classical_inventory.json')
result['exceptional_inventory_sha256']=sha(p/'exceptional_inventory.json')
result['lean_log_sha256']=sha(p/'lean.log')
result['negative_tests']=[]
import verify_classical_inventory as vc,verify_exceptional_inventory as ve
def rejected(msg,fn):
 try:fn()
 except AssertionError:
  result['negative_tests'].append(msg)
 else:raise ValueError('accepted omission: '+msg)
env,sites,program,used=vc.load(vc.BUNDLED)
assert program==cl['programs']
orig9=env['D4C9']
def drop(q,p,e):
 v=orig9(q,p,e)
 if q==8:v.remove('trial')
 return v
env['D4C9']=drop
rejected('Remove one triality class over q=8',lambda:vc.triality(env))
origC=ve.TABLES['C9']
g,seq=origC
assert len(seq.split())==24
ve.TABLES['C9']=(g,seq.replace(' twistedsub ',' '))
rejected('Delete C9 twisted square-subfield row',ve.craven)
ve.TABLES['C9']=origC
orig7=ve.TABLES['C7']
g,seq=orig7
ve.TABLES['C7']=(g,seq.replace(' trial ',' A1 ',1))
assert len(ve.TABLES['C7'][1].split())==15 and ve.TABLES['C7']!=orig7
try:ve.craven()
except AssertionError as err:
 assert str(err)=='changed Craven assignment'
 result['negative_tests'].append('Replace triality by A1 in C7/7 while preserving every row key')
else:raise ValueError('accepted incorrect C7/7 assignment')
finally:ve.TABLES['C7']=orig7
ve.check_l2_orders()
old_order=ve.AUT[2**11]
try:
 ve.AUT[2**11]//=11
 rejected('Remove the field factor 11 from Aut(L2(2048))',ve.check_l2_orders)
finally:ve.AUT[2**11]=old_order
env,sites,program,used=vc.load(vc.BUNDLED)
sites=cl['sites'].copy()
assert vc.index(sites,program)==cl['HR']
dropped=next(k for k in sites if sites[k]['constructor']=='OmegaNonIsometricImprimitives')
del sites[dropped]
rejected('Delete the nonisometric orthogonal pair constructor',lambda:vc.index(sites,program))
(p/'logs/integrity.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print(json.dumps(result,indent=1))
