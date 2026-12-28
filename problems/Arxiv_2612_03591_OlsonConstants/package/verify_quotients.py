"""Replay the short prime-kernel exclusions and compare with a literal oracle."""
if not __debug__:
    raise RuntimeError("assertions required")
from itertools import product
from math import isqrt, prod
from pathlib import Path
import json, os, subprocess, tempfile

BASE = Path(__file__).resolve().parent

def tri(t):
    return t * (t + 1) // 2

def target(g):
    n = prod(g)
    assert 129 <= n <= 323 and min(g) >= 2
    assert all(v % u == 0 for u, v in zip(g, g[1:]))
    t = isqrt(2*n-1)
    special = n % 2 and any(25*tri(s) == n for s in range(1, t+1))
    return t + 1 - int(bool(n%2 and tri(t)>n+1 and not special)) - int(bool(special and len(g)>1))

def literal(p, m, q):
    """No balancing, span pooling, score coding, or early successful exit."""
    elts = list(product(*(range(d) for d in q)))
    zero = elts[0]
    def add(x, y):
        return tuple((a+b)%d for a,b,d in zip(x,y,q))
    def scale(x, i):
        return tuple(i*a%d for a,d in zip(x,q))
    invol = [x for x in elts[1:] if add(x,x)==zero]
    dirs = [x for x in elts if x < scale(x,-1)]
    def distributions(total, caps):
        if not caps:
            if total == 0:
                yield ()
            return
        for a in range(min(total,caps[0])+1):
            for rest in distributions(total-a,caps[1:]):
                yield (a,)+rest
    for v in distributions(m,[p//2]+[m]*len(invol)+[p]*len(dirs)):
        b = v[1:1+len(invol)]
        a = v[1+len(invol):]
        base = tri(v[0]) + sum(tri(t-1) for t in b if t)
        if base >= p:
            continue
        span = {zero}
        for x, t in zip(invol, b):
            if t:
                span = span.union(add(x,y) for y in span)
        scores = {}
        for r in product(*(range(t+1) for t in a)):
            x, score = zero, base
            for y,t,c in zip(dirs,a,r):
                x = add(x,scale(y,c))
                score += c*(t-c)
            for delta in span:
                scores.setdefault(add(x,delta),[]).append(score)
        for values in scores.values():
            if max(values) < p and values.count(p-1) < 2:
                return False
    return True

def main():
    rows = json.loads((BASE/'quotient_cases.json').read_text())
    assert len(rows) == len({tuple(x['g']) for x in rows}) == 38
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'quotient'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3',
                        str(BASE/'quotient_exact.cpp'),'-o',str(exe)],check=True)
        def run(p,m,q,cap=100000000):
            out = subprocess.run([str(exe),str(p),str(m),str(cap),*map(str,q)],
                                 text=True,capture_output=True,check=True)
            assert not out.stderr
            lines = out.stdout.strip().splitlines()
            status,*words = lines[-1].split()
            u,h,k,checked,total,nodes,leaves,shortcuts = map(int,words)
            assert (u,h,k)==(p,prod(q),m) and status in ('pass','cap','score')
            if status == 'pass':
                assert len(lines)==1 and checked==total and nodes<=cap
            elif status == 'score':
                assert len(lines)==2 and lines[0].startswith('unresolved ') and nodes<=cap
            else:
                assert nodes==cap+1
            return status
        decisions = {True:0,False:0}
        for q in [(3,),(4,),(2,2),(5,),(6,),(7,),(8,),(2,4),(2,2,2),(3,3)]:
            for p in (3,5,7):
                for m in range(3,10):
                    result = literal(p,m,q)
                    assert run(p,m,q)==('pass' if result else 'score'), (p,m,q)
                    decisions[result] += 1
        assert min(decisions.values()) > 0
        print('Literal controls',decisions,flush=True)
        assert run(17,24,[19])=='score'
        assert run(13,19,[15])=='score'
        assert run(13,20,[15],1)=='cap'
        print('Two lower targets and one truncated search rejected',flush=True)
        for row in rows:
            g,m,p,i,q = (row[x] for x in ['g','k','p','coordinate','q'])
            assert target(g)==m and 0<=i<len(g) and g[i]%p==0
            assert p>=3 and all(p%j for j in range(2,isqrt(p)+1))
            quotient = g[:i]+[g[i]//p]+g[i+1:]
            assert sorted(x for x in quotient if x>1)==q and p*prod(q)==prod(g)
            assert run(p,m,q)=='pass', row
            print('pass',g,m,p,q,flush=True)
        print('PASS 38 quotient exclusions')
if __name__=='__main__':
    main()
