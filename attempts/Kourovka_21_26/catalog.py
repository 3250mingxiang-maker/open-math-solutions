"""Read GAP SmallGrp layer 2 as data. No evaluation of GAP code."""
if not __debug__:
    raise RuntimeError("assertions required")

from pathlib import Path
from urllib.request import urlopen
from hashlib import sha256
import re
from time import sleep

REV = 'a62d4682299ac3592b70ed45ae52e639a78694e6'
URL = 'https://raw.githubusercontent.com/gap-packages/smallgrp/' + REV + '/small2/'
DATA = Path(__file__).resolve().parent / 'small2'
HASHES = {name: h for h, name in (line.split() for line in
          (DATA / 'SHA256SUMS').read_text(encoding='ascii').splitlines())}

def factors(n):
    result = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            result.append(p)
            n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result

def needed(n):
    f = factors(n)
    return len(set(f)) >= 3 and len(f) >= 4

def sources():
    yield from ('col%d.z' % i for i in range(1,25))
    for n in (64,96,128,160,192,240,288,320,336,400,416,432,448,480,486,504,544,
              600,624,648,672,704,720,729,800,816,832,880,912,928,936,972):
        if needed(n):
            yield 'sml%d.z' % n
    for c in 'abcde':
        yield 'sml960.' + c

def fetch(name):
    path = DATA / name
    if not path.is_file():
        DATA.mkdir(exist_ok=True)
        for attempt in range(4):
            try:
                with urlopen(URL + name,timeout=25) as f:
                    data = f.read()
                assert b'SMALL_GROUP_LIB' in data
                assert sha256(data).hexdigest() == HASHES[name], name
                path.write_bytes(data)
                break
            except Exception:
                if attempt == 3:
                    raise
                sleep(1)
    data = path.read_bytes()
    assert sha256(data).hexdigest() == HASHES[name], name
    return data

def entries():
    counts = {}
    for name in sources():
        data = fetch(name).decode('ascii').replace('\\\n','')
        for match in re.finditer(r'SMALL_GROUP_LIB\[\s*(\d+)\s*\](?:\[\s*(\d+)\s*\])?\s*:=\s*\[(.*?)\]\s*;',data,re.S):
            n = int(match[1])
            if not needed(n):
                continue
            offset = (int(match[2] or 1)-1)*2500
            assert counts.get(n,0) == offset, (n,offset,counts)
            row = ''.join(match[3].split())
            codes = re.findall(r'\[[^][]*\]|\d+',row)
            assert ','.join(codes) == row, (name,n,row[:120])
            for i, code in enumerate(codes,offset+1):
                yield n, i, int(code) if code.isdigit() else code
            counts[n] = offset + len(codes)
    assert set(counts) == {n for n in range(1,1001) if needed(n)}
    assert counts[960] == 11394

if __name__ == '__main__':
    from collections import Counter
    hashes = []
    for name in sources():
        data = fetch(name)
        print(name, len(data), flush=True)
        hashes.append(sha256(data).hexdigest()+'  '+name)
    assert hashes == (DATA / 'SHA256SUMS').read_text(encoding='ascii').splitlines()
    counts = Counter()
    ns = Counter()
    for n,i,c in entries():
        counts[n] += 1
        if isinstance(c,str):
            ns[n] += 1
    print('Orders:',len(counts),'groups:',sum(counts.values()),'permutation entries:',sum(ns.values()))
    print(sorted(counts.items()))
    print(sorted(ns.items()))
