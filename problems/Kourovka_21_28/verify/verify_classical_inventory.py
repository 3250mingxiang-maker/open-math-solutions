"""Project the GAP source and audit its geometric actions, including triality.

See Classical.md for the all-parameter proof. Source coverage, finite witnesses
and the independent, wider mathematical list have distinct roles.
"""
if not __debug__:
    raise RuntimeError("Enable assertions")
import json, sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from gap_rows import load,prime_data,ROOT,PIN,ordermod
from classical_sources import index
from linear import primes,T
import high_rank as high, symplectic as sp, signed as sw, round2_classical as small

BUNDLED=ROOT/'research'/'ClassicalMaximals'
FIELDS=(2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,49,64,81,121,125,
        128,169,243,256,343,729,2401,4096,2**30)
# Independently specified KL/HR families. Subgroups in the kernel of the
# action on a pair of inequivalent summands are reducible (C2 last case).
SCHEMA={}
def add(c,fam,method,names):
    for name in names.split():
        assert name not in SCHEMA
        SCHEMA[name]=(c,fam,method)
add(1,'LUSO','subspace','''SLStabilizerOfSubspace SUStabilizerOfIsotropicSubspace
  SUStabilizerOfNonDegenerateSubspace SpStabilizerOfIsotropicSubspace SpStabilizerOfNonDegenerateSubspace
  OmegaStabilizerOfIsotropicSubspace OmegaStabilizerOfNonDegenerateSubspace OmegaStabilizerOfNonSingularVector''')
add(2,'LUSO','blocks','ImprimitivesMeetSL SUNonDegenerateImprimitives SpNonDegenerateImprimitives OmegaNonDegenerateImprimitives')
add(2,'USO','dual pair','SUIsotropicImprimitives SpIsotropicImprimitives OmegaIsotropicImprimitives')
add(2,'O','subspace','OmegaNonIsometricImprimitives')
add(3,'LUSO','extension','GammaLMeetSL GammaLMeetSU SymplecticSemilinearSp GammaLMeetOmega')
add(3,'SO','unitary','UnitarySemilinearSp UnitarySemilinearOmega')
add(3,'O','bilinear extension','OrthogonalSemilinearOmega')
add(4,'LUSO','tensor','''TensorProductStabilizerInSL TensorProductStabilizerInSU TensorProductStabilizerInSp
  SymplecticTensorProductStabilizerInOmega OrthogonalTensorProductStabilizerInOmega''')
add(5,'LUSO','subfield','SubfieldSL UnitarySubfieldSU SubfieldSp SubfieldOmega')
add(5,'U','bilinear','OrthogonalSubfieldSU SymplecticSubfieldSU')
add(6,'LUSO','extraspecial','ExtraspecialNormalizerInSL ExtraspecialNormalizerInSU ExtraspecialNormalizerInSp ExtraspecialNormalizerInOmega')
add(7,'LUSO','tensor power','''TensorInducedDecompositionStabilizerInSL TensorInducedDecompositionStabilizerInSU
  TensorInducedDecompositionStabilizerInSp OrthogonalEvenTensorInducedDecompositionStabilizerInOmega
  OrthogonalOddTensorInducedDecompositionStabilizerInOmega SymplecticTensorInducedDecompositionStabilizerInOmega''')
add(8,'L','form','OrthogonalNormalizerInSL SymplecticNormalizerInSL UnitaryNormalizerInSL')
add(8,'S','quadratic form','OrthogonalInSp')
ROUTES={'L':'5,8,9','U':'6-8,10,13','S':'6-7,11,14,16-19','O':'12,15-19'}
def prime(b):return b>=2 and prime_data(b)==((b,1),)
def valid_form(s,m):return s in ((0,) if m%2 else (-1,1))
def structure(G,D,Q,E,name,A):
    c,tags,w=SCHEMA[name]
    (p,e),=prime_data(Q)
    assert G in tags and all(x==int(x) for x in A)
    if c==1:
        if G=='O':
            assert A[:3]==(E,D,Q)
            if len(A)==3:assert not Q%2
            elif len(A)==4:assert 0<A[3]<=D//2-(E==-1) and not (E==1 and A[3]==D//2-1)
            else:
                s,k=A[3:]
                assert 0<k<D and valid_form(s,k if E else D-k)
                if k%2:assert Q%2
        else:
            n,q,k=A
            assert (n,q)==(D,Q) and 0<k<D
            if G!='L':assert 2*k<=D
            if name=='SpStabilizerOfNonDegenerateSubspace':assert 4*k<D
        return 'subspace'
    if c==2:
        if w=='dual pair':
            assert A==(D,Q) and D%2==0
            if G=='O':assert E==1 and D%4==0
            if G=='S':assert Q%2
            return w
        if w=='subspace':
            assert A==(E,D,Q) and Q%2 and D%4==2 and E!=(-1)**((Q-1)*D//4)
            return w
        t=A[-1]; assert t>1 and D%t==0
        m=D//t
        if G=='O':
            assert A[:3]==(E,D,Q)
            s=A[3]; assert valid_form(s,m)
            if s:assert E==s**t
            else:
                assert Q%2 and (t%2 or E==(-1)**((Q-1)*D//4))
                if m==1:assert e==1
        else:assert A[:-1]==(D,Q) and (G!='S' or m%2==0)
        return 'monomial' if m==1 else w
    if c==3:
        if w=='unitary':
            assert A==(D,Q) and not D%2
            assert Q%2 if G=='S' else E==(-1)**(D//2)
        elif w=='bilinear extension':
            eps,s,n,q=A
            assert (eps,n,q)==(E,D,Q) and D%2==0
            assert s==E if D%4==0 else (s==0 and Q%2)
        else:
            b=A[-1]
            assert A[:-1]==((E,D,Q) if G=='O' else (D,Q))
            assert prime(b) and D%b==0
            if G in 'UO':assert b%2
            if G=='S':assert (D//b)%2==0
            return 'soluble' if b==D else 'odd extension' if b%2 else 'bilinear extension' if G=='S' else 'quadratic extension'
        return w
    if c==4:
        m,n,q=A[-3:]; assert m*n==D and min(m,n)>1 and q==Q
        if G=='S':
            assert Q%2 and m%2==0 and valid_form(A[0],n)
        if G=='O':
            if name.startswith('Symplectic'):assert E==1 and not (m%2 or n%2)
            else:
                eps,s1,s2=A[:3]
                assert Q%2 and eps==E and valid_form(s1,m) and valid_form(s2,n)
                if m%2==0:assert E==(s1 if n%2 else 1)
                else:assert E==s2==0
        return w
    if c==5:
        if w=='bilinear':
            assert A[-2:]==(D,Q)
            if len(A)==3:assert Q%2 and valid_form(A[0],D)
            else:assert D%2==0
        else:
            n,r,a,f=A[1:-1] if G=='O' else A
            assert (n,r,a)==(D,p,e) and f>0 and not e%f and prime(e//f)
            b=e//f
            if G=='U':assert b%2
            if G=='O':
                assert A[0]==E and valid_form(A[-1],D)
                assert E==A[-1] if b%2 else E in (0,1)
            return 'square subfield' if b==2 else 'odd subfield'
        return w
    if c==6:
        r,m,q=A if G in 'LU' else (2,*A)
        assert prime(r) and r**m==D and q==Q
        if r==2:
            assert q%2 and e==1
            if G=='L' and D>2:assert Q%4==1
            if G=='U':assert Q%4==3
            if G=='O':assert E==1
        else:
            assert G in 'LU'
            assert (e%2 and ordermod(p,r)==e) if G=='L' else ordermod(p,r)==2*e
        return w
    if c==7:
        m,t,q=A[-3:]; assert m>1 and t>1 and m**t==D and q==Q
        if G in 'LU':assert m>=3
        if G=='S':assert m%2==0 and t%2 and q%2
        if G=='O':
            if 'Even' in name:assert E==1 and m%2==0 and q%2 and A[0] in (-1,1)
            elif 'Odd' in name:assert E==0 and m%2 and q%2
            else:assert E==1 and m%2==0 and (q*t)%2==0
        return w
    assert c==8 and A[-2:]==(D,Q)
    if G=='S':assert A[0] in (-1,1) and not Q%2
    elif name.startswith('Orthogonal'):assert Q%2 and valid_form(A[0],D)
    elif name.startswith('Unitary'):assert not e%2
    else:assert D%2==0
    return w


# BHR 8.50. Keep both entries of every split Aut-class separate. The
# novelty conditions N1-N6 require an outer automorphism (see Classical.md).
def bhr(q):
    (p,a),=prime_data(q)
    d=1+q%2
    C={'P1':1,'P4':2,'P2':1,'line':d,'TwoO7':2*d,'plane-':1,
       'SU4':2,'4-':1,'4+@2':2}
    if q%2:C.update({'3+5':2,'2x4':4})
    if q>=4:C.update({'plane+':1,'pair':2})
    if q>=7:C['2+']=1
    if q!=3:C['2-']=1
    if q>=3:C['4+']=1
    if a==1 and q%2:
        C['2o8+2d8.g']=4
        if q%8 in (1,7):C.update(monomial=4,extraspecial=8)
    if a%2==0:C.update({'sub+2':d*d,'sub-2':d,'TwoOminus8':2*d})
    for b,f in prime_data(a):
        if b%2:C['sub+'+str(b)]=1
    if q%3==1:C['l3qdim8']=d*d
    if q%3==2 and q!=2:C['u3qdim8']=d*d
    if a%3==0:C['trial']=2*d*d
    if q==2:C.update({'a9d8.g':1,'2a9d8.g':2})
    if q==5:C.update({'a10d9.g':4,'2a10d16.g':8,'2sz8d8f5.g':8})
    return C
def identify(site,A):
    l=int(site.split('.')[1])
    if l==3592:return 'P'+str(A[-1])
    if l==3642:return {1:'line',3:'3+5'}[A[-1]]
    if l in (3687,3690):return str(8//A[-1])+{1:'+',-1:'-'}[A[-2]]
    if l==4022:return 'sub+'+str(A[3]//A[4])
    return {3656:'line',3622:'plane+',3627:'plane-',3706:'monomial',4056:'extraspecial',
         3740:'pair',3789:'4+@2',3818:'SU4',3852:'2x4',4008:'sub+2',4010:'sub-2'}[l]
def triality(env):
    trials={}
    # After D=8 substitution, the odd-prime C5 loop is additive and
    # independent of its prime argument. All remaining guards factor
    # through this finite quotient. See Appendix A4 for the reduction.
    def state(q,e):
        return (min(q,6),q%24,e==1,e%2,e%3==0)
    required={state(p**e,e) for p in (2,3,5,7,11,13,17,19,23,29,73)
              for e in (1,2,3,4,5,6)}
    assert len(required)==38
    seen={}
    loop=env['C5SubgroupsOrthogonalGroupGeneric']
    for q in sorted(set(FIELDS)|{73,73**3,73**5}|{p**e for p in (2,3,5,7,11,13,17,19,23) for e in (1,2,3,4,5,6,9,10,12,15,30)}):
        (p,e),=prime_data(q)
        raw=env['O'](1,8,q)
        obs=Counter(identify(site,A) for site,_,A in raw)
        obs.update(env['D4C9'](q,*prime_data(q)[0]))
        assert dict(obs)==bhr(q),(q,obs,bhr(q))
        trials[str(q)]=dict(obs)
        ignored={'sub+'+str(b) for b,_ in prime_data(e) if b%2}
        assert all(obs[k]==1 for k in ignored)
        remainder={k:v for k,v in obs.items() if k not in ignored}
        assert seen.setdefault(state(q,e),remainder)==remainder
        assert Counter(identify(s,a) for s,_,a in loop(1,8,q))==Counter(
            {k:v for k,v in obs.items() if k.startswith('sub')})
    assert set(seen)==required
    print('D4 field guard states (separate odd-prime subfield loop)',len(seen))
    assert [sum(trials[str(q)].values()) for q in (2,3,4,5)]==[17,27,23,55]
    return trials

def source(folder):
    env,sites,program,used=load(folder)
    assert len(sites)==89 and set(SCHEMA)=={r['constructor'] for r in sites.values()}
    for r in sites.values():
        c,g,w=SCHEMA[r['constructor']]
        assert r['category']==c and r['type'] in g
        r.update(method=w,sections=ROUTES[r['type']],witnesses={},copies=0)
    def process(G,D,Q,E=0):
        for site,name,A in env[G](*(([E] if G=='O' else [])+[D,Q])):
            try:
                method=structure(G,D,Q,E,name,A)
            except Exception:
                print(G,D,Q,E,site,name,A);raise
            r=sites[site];r['copies']+=1
            r['witnesses'].setdefault(method,[D,Q,E,list(A),env['all']])
    for G,first in zip('LUSO',(2,3,4,7)):
        for D in range(first,41):
            if G=='S' and D%2:continue
            for Q in FIELDS:
                if (G,D,Q) in [('L',2,2),('L',2,3),('U',3,2),('S',4,2)]:continue
                if G=='O' and D%2 and not Q%2:continue
                for E in ([0] if G!='O' or D%2 else [1,-1]):process(G,D,Q,E)
    for D in (64,125,216,256):
        for q in (3,5,8):
            for G in 'LUSO':
                if G=='S' and D%2 or G=='O' and D%2 and not q%2:continue
                process(G,D,q,int(G=='O' and not D%2))
    env['all']=False
    process('L',4,5);process('S',4,4)
    env['all']=True
    assert used==set(sites) and all(x['copies']>0 for x in sites.values())
    assert not any(s.startswith('O7.') for s,_,a in env['O'](1,36,5))
    d4=triality(env)
    assert len(d4)==108
    print('GAP sources',len(program)-1,'geometric functions;',len(SCHEMA),'constructors;',len(used),'sites;',sum(r['copies'] for r in sites.values()),'witness copies')
    print('Split D4 full multiset comparisons',len(d4))
    hr=index(sites,program)
    assert len(hr)==59
    return dict(source_sha256=PIN,HR=hr,sites=sites,programs=program,triality=d4)


def balances():
    bounds={}
    def require(key,value):
        assert key not in bounds and value>T,(key,value)
        bounds[key]=str(value)
    # U, including every unresolved dimension in the exception table of §10.
    for n in range(4,17):
        v=sum(F(2,2*j+1) for j in range(n//2+1,n+1) if j%2)
        if n in (6,10,14):
            j=n//2
            require(f'U{n}/boundary',v+(1-F(1,j))*F(2,2*j+1))
            require(f'U{n}/even',v+F(1,n-1))
        else:require(f'U{n}/odd',v)
        for b in primes(n-1):
            if b>2 and n%b==0:require(f'U{n}/ext{b}',high.odd_extension(n,b,True))
    require('U4.5/C6',F(2,7));require('U9.2/C6',F(2,11)+F(2,15))
    for n in range(5,19):
        v=sum(F(1,2*j+1) for j in range(n//2+1,n+1))
        require(f'S{n}/long',v)
        if n==5:
            require('S5/2/blocks',v-F(1,7)+F(3,31))
            require('S5/2/pair',v-F(1,7)+F(1,9))
        for b in primes(n):
            if b>2 and n%b==0:
                require(f'S{n}/2/ext{b}',sp.exact(n,2,b*sp.gl(2*n//b,2**b)))
                if n<=8:
                    require(f'S{n}/odd/ext{b}',{5:F(2,7),6:F(1,9)+F(2,11),7:F(1,5)+F(2,11)}[n])
        if not n%2:
            require(f'S{n}/Sp@2',{6:F(2,9)*F(2,3)+F(2,11),8:F(2,11)+F(2,15)}.get(n,high.quadratic_extension(n)))
    require('S8/C6',high.symplectic(8,False))
    require('S/C8/2',((1+F(1,4))*(F(419,1000)-F(1,162))+F(1,8)*(F(419,1000)-F(1,18)))/2)
    require('S/C8/4+', (1-F(4,15)-F(1,450))/2)
    initial=len(bounds)
    full=0
    for t,n in sw.families():
        if n==2:continue
        D=sw.dim(t,n)
        L=[d for d in sw.degrees(n,t) if 2*(d if d%2 else d//2)>n
           and not (n>=5 and t in '+-' and d==6)]
        require(f'{t}{n}/L',sw.miss(t,n,L))
        tests=[(2,'gl')] if t=='B' else [(2,'o')]
        if t!='B' and (t,n)!=('+',4):tests.extend([(2,'u'),(2,'gl')])
        tests.extend((b,'odd') for b in primes(D-1) if b>2 and not D%b and (t,n)!=('S',3))
        for b,kind in tests:
            v,flag=small.extension(t,n,b,kind)
            full+=flag
            require(f'{t}{n}/{kind}{b}',v)
    assert len(bounds)-initial==209 and full==21
    # Independently generate perfect powers within §18, without the GAP
    # prime-power filter. Include both signs and the alternating tensor form.
    composite={(m,t) for m in range(2,40) for t in range(2,6)
               if m**t<=39 and len(prime_data(m))>1}
    assert composite=={(6,2)}
    for form in ['O+','O-','Sp']:
        require(f'+18/C7/{form}6^2',sw.miss('+',18,[d for d in sw.degrees(18,'+')
               if (d if d%2 else d//2)>9]))
    require('D4/quadratic',(F(12,13)+1-F(15,63))/6)
    require('D4/trial',(F(6,7)+F(12,13))/6)
    small.geometry()  # rank 2, symplectic rank 3 and signed special cases
    small.fixed()     # signed and extraspecial exponents, D4 fixed orders
    small.tables()    # including all small triality copies
    print('Additional exact bounds including §18 checks',len(bounds),'min',min((F(v),k) for k,v in bounds.items()))
    return bounds
if __name__=='__main__':
    assert len(sys.argv)<=2
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else BUNDLED
    print('Reading',folder.resolve())
    ledger=source(folder)
    if folder.resolve()!=BUNDLED.resolve():
        assert load(BUNDLED)[2]==ledger['programs']
    ledger['bounds']=balances()
    (ROOT/'classical_inventory.json').write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n',encoding='utf8')

