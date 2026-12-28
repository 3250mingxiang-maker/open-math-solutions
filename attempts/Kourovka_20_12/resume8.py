"""Validate the open marking-5 checkpoints. Optionally continue sequentially.
These data are deductions, not refutations. Learned SAT clauses are not saved.
"""
if not __debug__: raise RuntimeError('assertions required')
import argparse,sys,subprocess,json,lzma,os
from pathlib import Path
from hashlib import sha256
from audit_round8 import OPEN5,pack
from extend8 import rebuild8,taskfile
from fifth8 import cases5

F=Path('round8-open.xz')
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--collect',action='store_true')
    ap.add_argument('--resume',type=int)
    a=ap.parse_args()
    assert OPEN5
    if a.collect:
        rs={str(j):json.loads(taskfile(5,j).with_suffix('.part').read_bytes()) for j in OPEN5}
    else:
        rs=json.loads(lzma.decompress(F.read_bytes()))
    assert list(rs)==list(map(str,OPEN5))
    for j in OPEN5:
        m,w=cases5()[j]
        r=rs[str(j)]
        p,s=rebuild8(j,r,5)
        assert len(r)==5 and s[4]==len(r[3]) and s[5]==len(r[2])+len(r[4])
        assert all(all(0<abs(t)<=p.count for t in row) for row in p.rows)
        print('OPEN',j,m,w.decode(),'joins',len(r[3]),'units',len(r[2]),'conflicts',len(r[4]),
              'clauses',len(p.rows),'sha256',sha256(pack(r)).hexdigest(),flush=True)
    if a.collect:
        F.write_bytes(lzma.compress(pack(rs),preset=3))
    print('PASS checkpoint deductions only',sha256(F.read_bytes()).hexdigest(),flush=True)
    if a.resume is not None:
        assert a.resume>0
        for j in OPEN5:
            f=taskfile(5,j).with_suffix('.part')
            if not f.exists(): f.write_bytes(pack(rs[str(j)]))
            else: print('Keeping existing local checkpoint',f,flush=True)
            subprocess.run([sys.executable,'-B','-u','extend8.py','5',str(a.resume),str(j)],
                           env={**os.environ,'RESUME_8':'1'},check=True)
if __name__=='__main__': main()
