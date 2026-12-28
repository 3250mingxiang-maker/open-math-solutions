"""Refute marked tables using the structural clauses alone.

Use the original signed-clause auditor and two solvers, plus text LRAT on
disk so that the positive-hint checker also works on Windows. Index 0 and
5 of 444 are deliberately omitted (conditional extra assumptions).
"""
if not __debug__:
    raise RuntimeError("assertions required")
import os, argparse, shutil
from pathlib import Path
os.environ['KOUROVKA_NATIVE']='1'
import table_trace, table_checks, table_clauses, avoid_search, trace_triples
from continuation_sieve import MIX, FOUR, HERE, tables, earlier, inspect

class Pending(Exception):pass

def unrefined(*args,**kwargs):
    raise Pending

def on_disk(cnf,folder,checker,n,m,stream):
    return trace_triples.certify(cnf,folder,checker,n,m,stream=False)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('size',choices=('354','444'))
    ap.add_argument('--start',type=int,default=0)
    ap.add_argument('--stop',type=int)
    ap.add_argument('--list',type=Path,help='replay only indices from this verified-row log')
    args=ap.parse_args()
    assert os.environ.get('PYTHONHASHSEED')=='0' and shutil.which('cadical')
    size=MIX if args.size=='354' else FOUR
    assert table_checks.catalogue(size)==tables(size)
    table_trace.certify=on_disk
    avoid_search.learn=lambda v: None
    table_clauses.fast_refine=unrefined
    folder=HERE/'.work'/('frontier-'+args.size)
    folder.mkdir(parents=True,exist_ok=True)
    checker=HERE/'.work'/('check_rup.exe' if os.name=='nt' else 'check_rup')
    assert checker.is_file()
    rows=tables(size)
    take=None
    if args.list:
        take={int(t.split()[1]):t for t in args.list.read_text().splitlines() if t.startswith(args.size+' ')}
        assert take
    done=0
    for i in range(args.start,len(rows) if args.stop is None else args.stop):
        if i in earlier(size) or (size==FOUR and i in (0,5)):continue
        if take is not None and i not in take:continue
        if not inspect(size,rows[i]).startswith('open'):continue
        try:
            row=table_trace.case(size,i,folder,checker,0,test=done==0)
        except Pending:
            if take is not None:raise
            print('OPEN',args.size,i,flush=True)
            continue
        assert row[4]=='proved' and row[6]==row[7] and not any(row[8:13])
        if take is not None:assert ' '.join(map(str,row))==take.pop(i)
        print(*row,flush=True)
        done+=1
    assert not take
    print('PASS',args.size,done,'structural refutations',flush=True)
if __name__=='__main__':main()
