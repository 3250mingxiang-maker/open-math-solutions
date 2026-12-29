"""Verify norm5.json independently of explore.py. No third-party packages.
Check the coefficients on input SUBSEQUENCES, including every left/right context.
This certifies a finite lower bound, not a disproof of the uniform conjecture.
"""
from itertools import product
from math import comb
from pathlib import Path
import json


def binary_words():
    for n in range(9):
        for t in product("xy",repeat=n):
            s = ''.join(t)
            if s.count("x") <= 4 and s.count("y") <= 4:
                yield s


def subword_count(u, t):
    """Count occurrences of t as a subsequence of u, modulo 5."""
    dp = [1]+[0]*len(t)
    for x in u:
        for i in range(len(t),0,-1):
            if x == t[i-1]:
                dp[i] = (dp[i] + dp[i-1]) % 5
    return dp[-1]


def difference(n):
    return sum((-1)**(n-k)*comb(n,k)*k**4 for k in range(n+1)) % 5


def verify():
    W = list(binary_words())
    certificate = json.loads(Path(__file__).with_name("norm5.json").read_text(encoding='ascii'))
    assert len(W) == 251 and len(certificate) == 77
    assert all(v in W and type(c) is int and 0 < c < 5 for v,c in certificate.items())
    # Coefficient of t in N(g(u)) equals the number of subsequences t
    # of u^j summed over j. N(g) = (g-1)^4 in characteristic five.
    support = {v[i:j] for v in certificate for i in range(len(v)+1)
               for j in range(i+4,len(v)+1)}
    diffs = {}
    for w in W:
        row = {}
        for t in support:
            if w.count('x') > t.count('x') or w.count('y') > t.count('y'):
                continue
            val = sum(subword_count(w*j,t) for j in range(5))
            # Invert the subword incidence matrix to recover coefficients.
            val -= sum(subword_count(w,u) * diffs[u][t] for u in diffs
                       if len(u)<len(w) and t in diffs[u])
            if val % 5:
                row[t] = val % 5
        diffs[w] = row
    checked = 0
    for u in W:
        for v in W:
            if len(u)+len(v)>4:
                continue
            middle = {s[len(u):len(s)-len(v)]: c for s,c in certificate.items()
                      if len(s)>=len(u)+len(v)+4 and s.startswith(u) and s.endswith(v)}
            for w in W:
                lhs = sum(c*diffs[w].get(t,0) for t,c in middle.items()) % 5
                rhs = 0 if u or v else difference(w.count('x'))*difference(w.count('y')) % 5
                assert lhs == rhs, (u,v,w,lhs,rhs)
                checked += 1
    print(f'PASS: {checked} context/subsequence identities mod 5, {len(W)} input words')
    print('N(g) = a^4 b^4 Z in the quotient by the two-sided annihilator of the functional.')
    print('Degree 9 lower-bound certificate verified. No claim for unbounded degree.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    verify()
