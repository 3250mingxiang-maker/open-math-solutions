"""Check an alternative to the S5 count on p. 28 of Häsä (2012).

Read the 2016 corrected tables of F. Lübeck, extracted with pdftotext -layout.
No dependency on a candidate script or coefficient. See class_count.md.
"""
from pathlib import Path
import re
from collections import Counter, defaultdict
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
directory=Path(__file__).resolve().parent/'data'
assert sha256((directory/'lubeck.pdf').read_bytes()).hexdigest()=='1da5e0802fdc022dc9334f7f8d316063198db88d385c10763ffa5cffce665d9b'
data=(directory/'lubeck.txt').read_text(encoding='utf-8')
data=data[data.index('6.6. Case A2'):]
data=data[:data.index('References')]
sections=[]
rows=defaultdict(list)
for line in data.splitlines():
    head=re.match(r'6\.(\d+)\.\s+Case ([A-G]\d+)',line)
    if head:
        assert int(head[1])==6+len(sections)
        t=head[2]
        sections.append(t)
    entries=list(re.finditer(r'(?<![\d,])(\d+)\s+\(([0-9,]+)\)',line))
    for i,m in enumerate(entries):
        d=int(m[1])
        if d>31:continue
        assert i==0 and not line[:m.start()].strip()
        w=m[2]
        assert len(w.split(',') if ',' in w else w)==int(t[1:])
        rows[t].append((d,w))
assert len(sections)==48==len(set(sections))
counts=defaultdict(Counter)
for t in sections:
    l=int(t[1:])
    assert rows[t][0]==(1,'0'*l)
    assert any(d>1 for d,w in rows[t]) or t in ('E7','E8')
    if t.startswith('A') and l>11:continue # Table 2 handles all ranks >11.
    for d,w in rows[t]:
        if d>=8:counts[d][t]+=1
assert (16,'1000') in rows['B4'] and (25,'0001') in rows['F4'] and (26,'0001') in rows['F4']
def factor(t):
    if t[0]=='A':return 4 # restore dual, allow both twists
    if t=='D4':return 3
    if t[0]=='D' or t in ('B2','G2','F4','E6'):return 2
    return 1
print('degree, small ranks except A1, other ranks and Tits, total, degree multiplicities before weighting')
answer=[]
for n in range(8,32):
    low=sum(factor(t)*x for t,x in counts[n].items())
    # At each degree count A1 once and allow all five additional B,C,D possibilities
    # starting at 24. Extra six for Tits uniformly, even when its degree cannot occur.
    extra=1+4*(n>=13)+5*(n>=24)+6
    answer.append(low+extra)
    print(n,low,extra,low+extra,dict(counts[n]))
assert max(answer)==33
print('Maximum',max(answer),'at',[n for n,k in enumerate(answer,8) if k==max(answer)])
print('A single uniform S5 allowance of 35 is sufficient subject to the descent in the amendment.')


# Stress test a possible extra class-splitting factor in the S4 input.
# The number 5 per presentation is a sufficient allowance, not an
# assertion by this script about the subgroup classification.
for n,C in enumerate(answer,8):
    ways=[(y,s) for y in range(2,n) for s in range(2,n.bit_length()) if y**s==n]
    if ways:print('proper power',n,ways,'restricted bound',C)
    for sigma in range(1,9):
        assert sigma*(C+5*len(ways)) <= 35*sigma+n
        assert sigma*(C+len(ways)+2) <= 35*sigma+n
print('Both S4 sensitivity tests passed for all degrees 8 to 31 and multipliers 1 to 8.')
