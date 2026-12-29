"""Fast consistency and replay checks. Does not replace the full search."""
from pathlib import Path
import json
from explore import direct_test, scan

def partition_counts(n):
    # Recurrence by allowed part sizes, independent of class_math.parts.
    ways=[[0,0] for _ in range(n+1)]
    ways[0][0]=1
    distinct_odd=[1]+[0]*n
    for a in range(1,n+1):
        for i in range(a,n+1):
            for s in (0,1):
                ways[i][s]+=ways[i-a][s^((a-1)%2)]
        if a%2:
            for i in range(n,a-1,-1):
                distinct_odd[i]+=distinct_odd[i-a]
    return ways[n][0],distinct_odd[n]

def run():
    assert Path('RESULT.json').is_file()
    r=json.loads(Path('RESULT.json').read_text(encoding='utf-8'))
    assert all(Path(f).is_file() for f in r['files'])
    a=[]
    for f in r['files']:
        if f.startswith('scan_'):
            a.extend(json.loads(Path(f).read_text()))
    assert [d['n'] for d in a]==list(range(5,38))
    for d in a:
        even,split=partition_counts(d['n'])
        assert d['classes']==even+split and d['representative_targets']==even
        assert d['certified_rows']==even*(even+split)
    totals=[sum(d[k] for d in a) for k in ['classes','certified_rows','trial_products','fallback']]
    totals.append(sum(d['classes']**2 for d in a))
    assert totals==[60931,371916982,17936145,174,373465077]
    j=json.loads(Path('bounded26.json').read_text())
    assert j['targets']==1205 and not any(j['unresolved_from_38'])
    assert [x['n'] for x in j['layers']]==list(range(1,130))
    assert sum(j['extra_swaps'])==2438668
    assert sum(x['even_pairs'] for x in j['layers'] if x['n']>=38)==2359763
    print('Partition counts, scan totals and support summary agree.')
    for n in range(4,9):
        direct_test(n)
    for n in (5,9,13):
        row=scan(n,check=True)
        assert all(x==a[n-5][k] for k,x in row.items() if not k.endswith('seconds'))
    print('Small scan replay matches all stored non-timing fields.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    run()
