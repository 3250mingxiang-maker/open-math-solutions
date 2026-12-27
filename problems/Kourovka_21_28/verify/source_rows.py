"""Read the mathematical columns on the cited Craven pages, without OCR.

The first caption closes the table. Group text spans by baseline, then
separate columns using the layout of the particular typeset page. Record
the outer-automorphism stabilizer only in the checksum, since the proof
works in the simple socle. Coordinates are PDF points.
"""
if not __debug__:
    raise RuntimeError("Enable assertions")
import hashlib, re
from pathlib import Path
import pymupdf
ROOT=Path(__file__).resolve().parent
PAGES={
 'C1':('cr',6,(193,351,373,433)),
 'C2':('cr',7,(182,409,430,490)),
 'C3':('cr',8,(182,424,441,501)),
 'C7':('cr',66,(291,370,430)),
 'C8':('cr',67,(281,380,440)),
 'C9':('cr',68,(286,381,451)),
 'C10':('cr',69,(292,390,450)),
 'E1.1':('e7',4,(146,390,419,480)),
 'E1.2':('e7',4,(284,)),
 'E4.1':('e7',19,(292,333,415,477))}
def digest(b):
    return hashlib.sha256(b).hexdigest()
def paper_rows(path):
    result={}
    for table,(file,num,edges) in PAGES.items():
        with pymupdf.open(path/(file+'.pdf')) as doc:
            pg=doc[num-1]
            caption=[w[1] for w in pg.get_text('words') if w[4]=='Table' and w[0]<80]
            idx=int(table=='E1.2')
            spans=[(*s['origin'],s['text'].strip()) for b in pg.get_text('dict')['blocks']
                   for line in b.get('lines',[]) for s in line['spans'] if s['text'].strip()]
            header=next(y for x,y,t in spans if t in (('Prime',) if idx else ('Subgroup','Group')))
            rows={}
            for x,y,t in spans:
                if not header+8<y<caption[idx]-1:continue
                k=round((y-header)/15.54)
                assert k>0 and abs((y-header)-15.54*k)<7.6,(table,k,t,y)
                col=sum(x>=edge for edge in edges)
                cells=rows.setdefault(k,['']*(len(edges)+1))
                cells[col]+=re.sub(r'\s+','',t)
            assert sorted(rows)==list(range(1,len(rows)+1)),table
            for i,cells in sorted(rows.items()):
                assert all(cells),(table,i,cells)
                result[f'{table}/{i}']=cells
    return result

