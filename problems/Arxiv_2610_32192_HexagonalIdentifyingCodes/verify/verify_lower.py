"""Integer replay, independent of the search and LP software.
Use build.cmd first. Default charge generation uses the CPU.
The --local-only switch verifies only the intermediate 54-site floor.
"""
from fractions import Fraction
from pathlib import Path
import sys,subprocess,json,hashlib,os
if not __debug__:raise SystemExit("run with assertions enabled")
from brick import d6,clauses,nb,rotate
from faces import G,Q,D0,translated,values,star_input,gpu_calc,cpu_calc

def check_rings(T):
    from holes import AC,ball
    sizes=[2993,509,236,135,85,55,28,16,10,3,0]
    previous=None
    for i,n in enumerate(sizes,1):
        reps={int(s.split()[0]) for s in Path(f'core{T}_{i}.txt').read_text().splitlines()}
        assert len(reps)==n and (previous is None or reps<=previous)
        previous=reps
    # Check all possible positions of a single exception in the radius-10
    # ball up to its dihedral symmetry. The exception is left unconstrained,
    # so these tests also exclude a ball with no high scores.
    A={j:AC(T,j) for j in [1,2]}
    count=0
    for m in range(11):
        for b in range(m//2+1):
            h=(m-b,b)
            # Using only a subset of interior positions relaxes the test.
            obj=A[1 if m<=7 else 2]
            assert obj.test(10,[h],limit=0)==(False,1),h
            count+=1
        print('excluded possible exception at distance',m,flush=True)
    print('at most one high face excluded in',count,'symmetry classes')
    assert count==36 and len(ball(10))==331
    return Fraction(2,len(ball(10)))

def check(name):
    dual=Path('Tsujimura.zip')
    assert hashlib.sha256(dual.read_bytes()).hexdigest()=='8160a801b9216385f4e6b3c442fb70b33214f4bc23509b46710c8a1f0c016409'
    d=json.loads(Path(name).read_text())
    L=d['floor'];P=d['prices']
    assert type(L)==int and 0<L<=1863400
    assert len(dict(P))==len(P)
    assert all(type(k)==type(v)==int and 0<=k<1<<42 and 0<abs(v)<10**9 for k,v in P)
    assert len(G)==54 and len(Q)==24 and len(clauses(G))==156
    assert all(sorted(translated(Q,d))==translated(Q,d) for d in D0)
    assert all(nb(v) - set(G) == set() for v in Q)
    assert all(nb(rotate(v))=={rotate(x) for x in nb(v)} for v in G)
    A=values()
    print('computing all 2^24 face entries',flush=True)
    energy=gpu_calc(A) if '--gpu' in sys.argv else cpu_calc(A)
    assert hashlib.sha256(energy).hexdigest()=='deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d'
    star_input(energy)
    print('enumerating all low stars',flush=True)
    exe=lambda s:str(Path(s+'.exe').resolve())
    full='--local-only' not in sys.argv and 'cover_bound' in d
    T=6750000 if full else 1863400
    with open('stars.in','rb') as f:
        subprocess.run([exe('stars'),str(T),'5000000','replay.bin'],stdin=f,check=True)
    assert Path('replay.bin').stat().st_size==(4808932 if full else 54995)*16
    # The order on the overlap is the induced lexicographic order on G.
    E=[v for v in G if (v[0]-2,v[1]) in G]
    assert len(E)==42
    h=[E.index((4-x,y))for x,y in E]
    v=[E.index((x,1-y))for x,y in E]
    # Half-turn about the centre (1,3/4) of G followed by the horizontal
    # offset (2,0) is the composite of the two edge reflections.
    assert all((4-x,1-y)==E[h[v[j]]] for j,(x,y)in enumerate(E))
    mask=sum(1<<G.index(q)for q in E)
    with open('prices.in','w') as f:
        print(L,len(P),mask,file=f);print(*h,file=f);print(*v,file=f)
        for k,p in P:print(k,p,file=f)
    dump=['replay_bank.txt',str(T)] if full else []
    subprocess.run([exe('check_star'),'prices.in','replay.bin',*dump],check=True)
    result=Fraction(18,43)+Fraction(L,2*7*65557800)
    assert str(result)==d['bound']
    if full:
        print('intermediate 54-site bound',result,float(result),flush=True)
        # Check the exact number of representatives and all pruning counts.
        output=subprocess.check_output([exe('rings'),'replay_bank.txt',str(T)],text=True)
        print(output,end='',flush=True)
        assert 'initial 4571712 2993 509 236 135 85 55 28 16 10 3 0 empty radius 11 ball 397' in output
        freq=check_rings(T)
        assert freq==Fraction(2,331)
        result+=freq*Fraction(T-L,917809200)
        assert str(result)==d['cover_bound']
        print('verified minimum high-face frequency',freq)
    print('verified lower bound',result,float(result))
    print('gap to 53/126',Fraction(53,126)-result)
    return result

if __name__=='__main__':
    args=[s for s in sys.argv[1:] if not s.startswith('--')]
    check(args[0] if args else 'lower_certificate.json')
