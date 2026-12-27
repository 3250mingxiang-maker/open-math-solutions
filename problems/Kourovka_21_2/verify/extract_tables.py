"""Read integer class centralizers and power maps from selected GAP CTblLib records.

Does not execute GAP expressions. Only tables with full integer data are admitted.
Download is optional if the small, derived tables.json is already present.
"""
import hashlib
import json
import math
from pathlib import Path
import re
import tarfile
from collections import Counter
from urllib.request import urlopen

ARCHIVE = Path("ctbllib.tar.gz")
URL = "https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz"
DIGEST = "f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434"


def record(s, start):
    # Start just after the name and comma. The next field contains a list of strings.
    a = re.match(r'\s*\[(?:\s|,|"(?:[^"\\]|\\.)*")*\]\s*,\s*\[([0-9,\s]+)\]\s*,\s*\[', s[start:start+50000])
    if not a:
        return
    cen = [int(x) for x in a[1].split(',') if x.strip()]
    n, k = cen[0], len(cen)
    if not n or any(c <= 0 or n % c for c in cen) or sum(n//c for c in cen) != n:
        return
    pos = start+a.end()
    i, orders = 1, [1]*k
    remaining = n
    while True:
        a = re.compile(r'\s*(?:\[([0-9,\s]+)\])?\s*([,\]])').match(s, pos)
        if not a:
            return
        if a[1]:
            if i < 2 or remaining % i:
                return
            if any(i % d == 0 for d in range(2, math.isqrt(i)+1)):
                return
            while remaining % i == 0:
                remaining //= i
            mp = [int(x)-1 for x in a[1].split(',') if x.strip()]
            if len(mp) != k or min(mp)<0 or max(mp)>=k:
                return
            for j in range(k):
                # The tail length before reaching a cycle equals v_i(order).
                seen = {}
                r = j
                while r not in seen:
                    seen[r] = len(seen)
                    r = mp[r]
                orders[j] *= i**seen[r]
        pos = a.end()
        if a[2] == ']':
            break
        i += 1
    if remaining != 1 or orders.count(1)!=1 or orders[0]!=1:
        return
    profile = Counter()
    for d,c in zip(orders,cen):
        if c % d:
            return
        profile[d] += n//c
    return dict(sorted(profile.items()))


def main():
    if not ARCHIVE.exists():
        with urlopen(URL, timeout=120) as response:
            data = response.read()
        assert hashlib.sha256(data).hexdigest() == DIGEST
        ARCHIVE.write_bytes(data)
    assert hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == DIGEST
    db = {}
    with tarfile.open(ARCHIVE) as f:
        for member in f:
            if member.name.endswith('attr_asinfo.json'):
                attr = json.load(f.extractfile(member))
                almost = dict(attr['automatic'])
            if not re.search(r'/data/cto[^/]*\.tbl$',member.name):
                continue
            s = f.extractfile(member).read().decode('latin1').replace('\\\n','')
            for m in re.finditer(r'^MOT\(\s*"([^"]+)"\s*,',s,re.M):
                result = record(s, m.end())
                if result:
                    db[m[1]] = result
    simple = sorted([g for g,(soc,ix) in almost.items() if soc == g and ix == [1,1]])
    print('direct records',len(db),'simple identifiers',len(simple),'usable', len(set(simple)&db.keys()))
    print('simple read:', ' '.join(g for g in simple if g in db))
    print('missing:', ' '.join(g for g in simple if g not in db))
    assert db["A5"] == {1:1,2:15,3:20,5:24}
    assert db["A6"] == {1:1,2:45,3:80,4:90,5:144}
    Path('tables.json').write_text(json.dumps(dict(profiles=db, simple=simple, almost=almost),
                                             separators=(',',':')),encoding='utf-8')


if __name__ == "__main__":
    main()
