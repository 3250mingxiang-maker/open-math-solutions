"""Cross-check the new exclusions and compute the disjoint union with Section 171.

Uses the tuple-word generator independently of the byte-word sieve. This
is a record audit for the SAT part. Use check_frontier.py for a fresh proof.
"""
if not __debug__: raise RuntimeError("assertions required")
from collections import Counter
from hashlib import sha256
from itertools import product, permutations
from pathlib import Path
import os
os.environ['KOUROVKA_NATIVE']='1'
from audit_tables import collect, controls
from continuation_sieve import MIX, FOUR, HERE, tables, earlier, intervals
from active_tables import parse, path, cells
from table_clauses import requirements, directions, simplify
from small_triples import inverse, canonical
from table_checks import evaluate

def read(n):
    return (HERE/n).read_text(encoding='utf-8-sig').splitlines()

def direct(size,index,reason):
    pair=parse(path(size).read_text(encoding='ascii').splitlines()[index])
    if reason=='triangle':
        assert size==MIX and pair[0] in (((0,1),(1,2),(2,0)),((0,1),(2,1),(2,0)))
        return
    inp,steps=simplify(size,pair)
    verified=evaluate(size,tables(size)[index],steps)
    if reason=='substitution':
        assert inp is None and verified is None
        return
    assert inp and verified
    yes,no=requirements(size,inp,pair)
    yes.add(())
    assert not yes&no
    if reason=='conjugation':
        assert size==MIX
        for a,b,c in permutations(inp[0]):
            h=a+inverse(b)
            g=c+inverse(a)
            for t in (g,inverse(g)):
                if canonical(h+g+inverse(h)+t) in yes:return
        raise AssertionError(index)
    assert reason=='partners'
    for side,A,B,C,end in directions(size,inp,pair):
        for e in cells(side):
            i,j=e[0]
            p=A[i]+B[j]
            hits=0
            for c in C:
                if all(canonical(p+c+inverse(a+b+d)) not in yes
                       for a,b,d in product(A,B,C) if d!=c):
                    hits+=1
            if hits<len(e)-1:return
    raise AssertionError(index)

def parse_runs(s):
    ids=[]
    for t in s.split(','):
        a,*b=map(int,t.split('-'))
        ids.extend(range(a,(b[0] if b else a)+1))
    assert intervals(ids)==s and len(set(ids))==len(ids)
    return ids

def audit(size):
    tag=''.join(map(str,size))
    total=len(tables(size))
    previous=earlier(size)
    old=read('trace-'+tag+'-partial.log')
    digest=sha256(('\n'.join(old)+'\n').encode('ascii')).hexdigest()
    assert 'PASS '+tag+' mutations and row coverage '+digest in read('tables-audit.log')
    collect(old,tag,sorted(previous))
    direct_ids=set()
    for line in read('continuation-sieve.log'):
        if not line.startswith(str(size)+' '):continue
        t=line[len(str(size))+1:].split()
        if t[0] not in ('triangle','conjugation','partners','substitution'):continue
        reason,n,encoded=t
        ids=parse_runs(encoded)
        assert len(ids)==int(n) and (previous|direct_ids).isdisjoint(ids)
        for i in ids:direct(size,i,reason)
        direct_ids.update(ids)
        print('PASS',tag,reason,len(ids))
    assert len(direct_ids)==(166 if size==MIX else 8)
    log=read('frontier-'+tag+'.log')
    candidates=set(range(total))-previous-direct_ids
    if size==FOUR:candidates-={0,5}
    got=[];proofs=[]
    for line,i in zip(log[:-1],sorted(candidates),strict=True):
        if line=='OPEN '+tag+' '+str(i):continue
        parts=line.split()
        assert parts[:2]==[tag,str(i)] and parts[4]=='proved' and parts[6]==parts[7]
        assert parts[8:13]==['0']*5
        proofs.append(line);got.append(i)
    assert log[-1]==f'PASS {tag} {len(got)} structural refutations'
    record=collect(proofs,tag,got)
    controls(proofs,tag,got)
    known=previous|direct_ids|set(got)
    assert len(known)==len(previous)+len(direct_ids)+len(got)
    assert size!=FOUR or not {0,5}&known
    print('PASS',tag,'structural',len(got),'RUP hints',record['hints'],
          'record SHA256',sha256(('\n'.join(proofs)+'\n').encode('ascii')).hexdigest())
    print('PASS',tag,'previous',len(previous),'new',len(known-previous),'total',len(known),'of',total,
          'remaining',total-len(known))
    print('REMAINING',tag,intervals(set(range(total))-known),flush=True)

if __name__=='__main__':
    for dims in (FOUR,MIX):audit(dims)
