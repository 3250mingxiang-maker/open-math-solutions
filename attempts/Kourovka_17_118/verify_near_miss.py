"""Confirm why both saved degree-19 candidates fail.
Independent scalar dynamic program, standard library only. Does not certify a group.
"""
from pathlib import Path
from functools import lru_cache
from math import factorial
from itertools import permutations
import json

p=7
invfact=[pow(factorial(i),-1,p) for i in range(p)]
@lru_cache(maxsize=None)
def scalar(w,t):
    """Coefficient of t in sum_{j=0}^6 (prod exp(letter in w))^j."""
    r=[1]+[0]*len(t)
    v=r[-1]
    for j in range(6):
        for x in w:
            for k in range(len(t),0,-1):
                for h in range(1,min(k,6)+1):
                    if t[k-h]!=x: break
                    r[k]=(r[k]+invfact[h]*r[k-h])%p
        v+=r[-1]
    return v%p

def verify():
    if not __debug__: raise SystemExit('Enable assertions.')
    data=json.loads(Path(__file__).with_name('near_miss19.json').read_text(encoding='ascii'))
    c=data['coefficients']
    inputs=[''.join(w) for w in permutations('xyz')]
    assert data['inputs']==inputs and len(c)==615
    assert all(len(w)==18 and w.startswith('xx') and w.endswith('zz') and
               w.rfind('x')<w.find('z') and all(w.count(a)==6 for a in 'xyz')
               and 0<v<7 for w,v in c.items())
    contexts={}
    for w,v in c.items():
        for i in range(13):
            for j in range(i+6,19):
                contexts.setdefault((w[:i],w[j:]),[]).append((w[i:j],v))
    def value(w,ctx):
        return sum(a*scalar(w,t) for t,a in contexts[ctx])%p
    for w in inputs:
        for ctx in contexts:
            assert value(w,ctx)==int(ctx==('',''))
    ctx=('xxxx','yzzzzz')
    assert value('xzyxz',ctx)==4
    print(f'PASS: near miss satisfies {len(inputs)*len(contexts)} relevant checks on 6 permutations.')
    print("REJECTED as a certificate: input xzyxz, context (xxxx,yzzzzz), value 4 instead of 0 mod 7.")
    data=json.loads(Path(__file__).with_name('near_miss19_large.json').read_text(encoding='ascii'))
    c=data['coefficients']
    assert len(data['inputs'])==12 and len(c)==3841
    assert all(len(w)==18 and w.startswith('xxx') and w.endswith('zzz')
               and all(w.count(a)==6 for a in 'xyz') and 0<v<7 for w,v in c.items())
    suffix='xyyyyyzzzz'
    terms=[(w[:-len(suffix)],v) for w,v in c.items() if w.endswith(suffix)]
    def at_suffix(input_word):
        return sum(v*scalar(input_word,t) for t,v in terms)%p
    assert all(at_suffix(u)==0 for u in data['inputs'])
    assert at_suffix('yxzyyzx')==2
    print("REJECTED 3841-term candidate: input yxzyyzx, context (empty,xyyyyyzzzz), value 2 instead of 0 mod 7.")

if __name__=='__main__':
    verify()
