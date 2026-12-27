"""Exact checks indexed by source table, physical row and rational form.

Craven's columns are read from PDFs. Other lists are mathematical transcriptions
in low_rank() and e8(), with references in Exceptional.md. No classification
theorem, embedding identification or published table is proved by this code.
"""
if not __debug__:
    raise RuntimeError('Enable assertions')
import os, re, json
from itertools import product
from collections import Counter
from pathlib import Path
from math import prod, gcd, factorial
from fractions import Fraction as F
from source_rows import paper_rows, digest, ROOT
os.chdir(ROOT)
from weyl import weyl, exc, prim, exps, T, is_prime_power
from exceptional_orders import fixed_rows, subfields, l2
from round2_exceptional import templates, low_checks
from projections import projection_checks
from alternating import partitions
from atlas_scan import read_tables

# The tokens encode the actual Lie factors. A_i and U_i mean rank i,
# @j means over F_(q^j), T3/T6 are the indicated cyclotomic tori.
# Central factors dividing q±1 and unipotent radicals need no token.
TABLES={
 'C1':('F4','ctF 3D4.2 L8 L8 L8 L13 L13 L13 L17 L17 L25 L27 L27 L27'),
 'C2':('E6','M12 J3 Tits L8 L11 L11 L13 L19 L19 L19 nov nov'),
 'C3':('2E6','Fi22 Tits L8 L11 L13 L19 nov nov'),
 'C7':('F4','proj proj proj proj proj D4normal trial proj A2+A2 U2+U2 A1+G2 sub A1 G2 local3'),
 'C8':('F4','proj proj proj D4normal trial A2+A2 U2+U2 sub ree4 '+'nov '*10),
 'C9':('E6','D5special A5 A1+A4 A2+A2+A1 A1+A5 A2+A2+A2 A2@2+U2 A2@3 '
            'D4 trial+T3 T1 T3 F4 C4 A2+G2 G2 A2 U2 sub twistedsub local3 nov nov nov'),
 'C10':('2E6','U5 D4- A2@2+A1 A2+A1@2 D5special A1+U5 U2+U2+U2 A2@2+A2 U2@3 '
               'D4 trial+T6 T2 T6 F4 C4 U2+G2 G2 A2 U2 sub local3 nov nov'),
 'E1.1':('E7','M12 HS Ru U33 U33 U38 U38 '+'L37 '*2+'L29 '*3+'L27 '*5+'L19 '*8+'L13 L13 nov nov'),
 'E1.2':('E7','L8 L7,L9'),
 'E4.1':('E7','D6 A6 A1+A5 A2+A1+A3 A2+A4 D5+A1 E6 A1+D6 A7 U7 A2+A5 U2+U5 '
               'A1+A1+A1+D4 A1@3+trial A1x7 A1@7 E6 2E6 T1 T2 A1+F4 G2+C3 A1+G2 A1+A1 '
               'A2 U2 A2 U2 A2 U2 A1 A1 D4 D4 trial sub')}
# Numerical factors here are *before* the scalar lift. The assertions below
# compare them by divisibility with the multiples actually used by fixed_rows.
AUT=dict(l2(2624))
def check_l2_orders():
    # Recover the prime-power exponent by trial division, independently of
    # the prime iterator and the exponent cut-off used in exceptional_orders.
    expected={}
    for s in range(4,2625):
        p=next(d for d in range(2,s+1) if s%d==0)
        u,f=s,0
        while u%p==0:
            u//=p
            f+=1
        if u==1:expected[s]=f*(s-1)*s*(s+1)
    assert AUT==expected
    print('Independent L2 order checks',len(expected))
FIX={
 'G2':{'U33':12096,'local2':8*168},
 'F4':{'3D4.2':3*211341312,'local3':27*5616},
 'E6':{'M12':95040,'J3':50232960,'Tits':35942400,'local3':3**6*5616},
 '2E6':{'Tits':35942400,'local3':3**6*5616},
 'E7':{'M12':95040,'HS':44352000,'Ru':145926144000,'U33':12096,'U38':6*8**3*63*513,'M22':887040}}
def sl(n,q,s=1):
    return q**(n*(n-1)//2)*prod(q**i-s**i for i in range(2,n+1))
FIX['E8']={
 'local5':125*sl(3,5),'local2':2**15*sl(5,2),'Borovik':60*720*2,
 **{'Alt'+str(i): (1440 if i==6 else factorial(i)) for i in range(5,19)},
 'M11':7920,'M12':190080,'J1':175560,'J2':1209600,'J3':2*50232960,'Th':90745943887872000,
 'L3.3':2*sl(3,3),'L3.4':4*sl(3,4),'U3.3':2*sl(3,3,-1),'U3.4':4*sl(3,4,-1),
 'L3.5':2*sl(3,5),'L4.3':2*sl(4,3),'L4.5':2*sl(4,5),'U3.8':6*sl(3,8,-1),
 'U4.2':51840,'Sp6.2':1451520,'O8+.2':6*174182400,'G2.3':2*4245696,
 'PSp4.5':5**4*24*624,'trial.2':3*211341312,'Tits':35942400,
 **{'Sz'+str(q):f*q*q*(q*q+1)*(q-1) for q,f in [(8,3),(32,5)]}}
ROWS={}
def add(key,g,shape,method,v,**extra):
    assert key not in ROWS and isinstance(v,F) and v>=T,(key,g,shape,v)
    # Intersect this range with the source conditions. At smaller fields
    # use the CT entries, even when the same family persists there.
    if key.startswith('CT/'):domain=g
    elif shape in ('ctF','Fi22'):domain='q=2'
    elif g=='G2' and 'at' in shape:domain='q='+shape[-1]
    elif key.startswith('Craven4.11/'):domain='q=8'
    else:domain={'G2':'q>=7','3D4':'q>=3','F4':'q>=3',
                 '2F4':'q=2^a, a odd >=3'}.get(g,'q>=2')
    ROWS[key]=dict(group=g,shape=shape,method=method,bound=str(v),bound_range=domain,**extra)
def fixed(g,name):
    if re.fullmatch('L[0-9]+',name):m=AUT[int(name[1:])]
    else:m=FIX[g][name]
    M,v=orders[g]
    assert any(a%m==0 for a in M),(g,name,m)
    return m,v
def factors(name):
    t,_,j=name.partition('@')
    j=int(j or 1)
    if t in ('T1','T2','T3','T6'):return {int(t[1])}-{1,2}
    if t=='trial':
        # q^(8j)+q^(4j)+1. Cancel BEFORE combining with the other factors.
        return (set(exps(12*j,0))-set(exps(4*j,0))|set(exps(6*j,0))|set(exps(2*j,0)))-{1,2}
    if t in ['E6','2E6','G2','F4','ree4']:
        L={'G2':[2,6],'F4':[2,6,8,12],'E6':[2,5,6,8,9,12],
           '2E6':[2,-5,6,8,-9,12],'ree4':[4,-3,-6]}[t]
    else:
        assert re.fullmatch('[AUCD][1-8]-?',t),t
        n=int(t[1])
        if t[0] in 'AU':L=[i*(-1 if t[0]=='U' and i%2 else 1) for i in range(2,n+2)]
        elif t[0]=='C':L=list(range(2,2*n+1,2))
        else:L=list(range(2,2*n,2))+[(-n if t.endswith('-') else n)]
    return {d for e in L for d in exps(j*abs(e),int(e<0)) if d>2}
def support(key,g,shape,**kw):
    groups=shape.replace('A1x7','+'.join(['A1']*7)).split('+')
    S=set().union(*(factors(x) for x in groups))
    # Every component prime <=7 is allowed for E, including the diagonal
    # kernels. F4 and 3D4 here have only primes 2,3 outside the listed factors.
    if 'E' in g:S|={3,4,6}
    v=prim(g,S)
    add(key,g,shape,'primitive degree exclusion',v,support=sorted(S),**kw)
def sub(key,g,twist=False,**kw):
    h,tests,tail=fields[g]
    assert h=={'E6':9,'2E6':9,'E7':4}.get(g,1)
    if 'columns' in kw:
        col=kw['columns']
        expected={'C7/12':'F4(q0)','C8/8':'F4(q0)','C9/19':'E6(q0).gcd(e,r)',
          'C9/20':'2E6(q0)','C10/20':'2E6(q0).gcd(e′,r)','E4.1/36':'E7(q0)·gcd(d,r)'}
        assert col[0]==expected[key]
        assert ('q=q20' if twist else 'q=qr0,roddprime' if g=='2E6' else 'q=qr0,rprime') in col
    # Verify divisibility for all possible gcd values, including the centre
    # of the ambient covering group. No factor for field automorphisms.
    c={'E6':3,'2E6':3,'E7':2}.get(g,1)
    for z in {1,c}:
        for bmod in range(c):assert h%(z*(1 if twist else gcd(z,bmod)))==0
    kind='2E6' if twist else g
    actual={(r,q):v for v,q,k,r in tests if k==kind}
    pairs={(r,r**b) for r in range(2,8) if is_prime_power(r) for b in (2,3,5)
           if r**b<64 and (not twist or b==2) and (g!='2E6' or b!=2)}
    assert set(actual)==pairs
    add(key,g,kind+' over subfield','subfield exponents',min(tail,*actual.values()),
        multiplier=h,finite=[(r,q,str(actual[r,q])) for r,q in sorted(pairs)],tail=str(tail),**kw)
def small():
    _,cc,fs,ms=read_tables()
    for g,n in [('G2(3)',10),('G2(4)',8),('G2(5)',7),('3D4(2)',9),('F4(2)',14),
                ("2F4(2)'",8),('2E6(2)',4),('U3(3)',4)]:
        labels=ms[g] if g!='2E6(2)' else ['Fi22','2E6(2)M8','2E6(2)M9','O10-(2)']
        assert len(set(labels))==len(labels)==n
        for h in labels:
            maps=[v for a,b,v in fs if (a,b)==(h,g) and v[0]==1 and v.count(1)==1]
            assert maps and all(set(v)<=set(range(1,len(cc[g])+1)) for v in maps)
            val=min(sum(F(1,c) for j,c in enumerate(cc[g],1) if j not in v) for v in maps)
            add('CT/'+g+'/'+h,g,h,'literal class fusion',val)
def ct(g,label=None):
    return min(F(v['bound']) for k,v in ROWS.items() if k.startswith('CT/'+g+'/') and
               (label is None or v['shape']==label))
def row(key,g,shape,**kw):
    if shape in ('sub','twistedsub'):return sub(key,g,shape=='twistedsub',**kw)
    if shape=='nov':
        assert any('Nov.' in x for x in kw['columns']) or key in ('E1.1/28','E1.1/29')
        assert key not in ROWS
        ROWS[key]=dict(group=g,method='outer novelty only',shape=shape,**kw)
        return
    if shape=='proj':v=proj['F4',1]
    elif shape=='D4normal':v=sim['F4','D4']
    elif shape=='D5special':
        binary=sim['E6','D5binary'] if g=='E6' else ct('2E6(2)','O10-(2)')
        v=min(binary,sim[g,'D5'])
    elif shape=='ctF':v=ct('F4(2)','L4(3).2_2')
    elif shape=='Fi22':v=min(ct('2E6(2)',x) for x in ['Fi22','2E6(2)M8','2E6(2)M9'])
    elif shape in FIX.get(g,{}) or re.fullmatch('L[0-9]+(,L[0-9]+)*',shape):
        pairs=[fixed(g,x) for x in shape.split(',')]
        return add(key,g,shape,'fixed order',min(v for m,v in pairs),multiples=[m for m,v in pairs],**kw)
    else:return support(key,g,shape,**kw)
    add(key,g,shape,'special test '+shape,v,**kw)
def craven():
    path=ROOT/'research'
    for fn,h in [('cr','4a4efbe7935da0edfc50d1be7f8c1f61a158758e5f46c0400a00905acf0a7884'),
                 ('e7','dccbf21220db7372a069a566c339e79d6add6659bbdcc5ad235e17eacc29c0cd')]:
        assert digest((path/(fn+'.pdf')).read_bytes())==h
    parsed=paper_rows(path)
    assert digest(repr(parsed).encode())=='947c85c440edb24aeea5dff0e2b7dde6c8d156488011a18fd3ec31ba00dbb296'
    expected={f'{k}/{i}':(g,t) for k,(g,line) in TABLES.items() for i,t in enumerate(line.split(),1)}
    assert parsed.keys()==expected.keys() and len(parsed)==182,(parsed.keys()^expected.keys())
    # Pin the manually reviewed correspondence as well as the PDF text.
    # Keeping all 182 keys while replacing a subsystem by a smaller one
    # must not silently change the estimate.
    routes=[(k,parsed[k],*expected[k]) for k in sorted(parsed)]
    assert digest(repr(routes).encode())=='da93251db3e06691a76100fd3d1b58ea369cdfe3541aefd7f12c53bda4767098', 'changed Craven assignment'
    for k,cells in parsed.items():
        g,t=expected[k]
        label=cells[-1] if k.startswith('E1.2/') else cells[0]
        if re.match(r'^L\d',t):
            assert {int(i) for i in re.findall(r'P[SG]L2\((\d+)\)',label)}=={int(i[1:]) for i in t.split(',')},k
        if t=='nov':assert 'Nov.' in ''.join(cells) or k in ['E1.1/28','E1.1/29']
        else:assert 'Nov.' not in ''.join(cells)
        if t=='sub':assert '(q0)' in label
        if t=='twistedsub':assert label=='2E6(q0)' and cells[1]=='q=q20'
        if t=='ree4':assert cells[1]=='qanoddpowerof2'
        row(k,g,t,columns=cells)
    print('Craven physical rows',len(parsed),Counter(k.split('/')[0] for k in parsed))
    # BK Remark 2.16(f) and deliberate upper bounds on all L2 parameters.
    for r in [7,8,9,13]:row('BK7/'+str(r),'E7','L'+str(r))
    assert {r for r in AUT if r<=37}=={r for r in range(4,38) if is_prime_power(r)}
    for r in AUT:
        if r<=37:fixed('E7','L'+str(r))
    fixed('E7','M22')


def low_rank():
    # The congruence subrows are kept separate even though the order test
    # holds over every field >=7. Small fields go to the complete CT sets.
    conditions={'local2':'q=p','L13p':'q=p, p mod 13 in 1,3,4,9,10,12',
      'L13p2':'q=p^2, p mod 13 in 2,5,6,7,8,11','L8p':'q=p, p mod 9 in 1,8',
      'L8p3':'q=p^3, p mod 9 in 2,4,5,7','U33':'q=p>=5','J1':'q=11',
      'PGL2':'p>7, q>=11 (bound allows p=7)','Ree':'odd field exponent',
      'sub':'all prime extension degrees'}
    for table,regime,items in [
      ('8.30','p=2','P1 P2 A1+A1 A2 U2 sub L13at4 J2at4'),
      ('8.41','p>=5','P1 P2 A1+A1 A2 U2 local2 sub L13p L13p2 L8p L8p3 U33 J1 PGL2'),
      ('8.42','p=3','P1 P2 A1+A1 A2 A2dual U2 U2dual local2at3 sub L13at3 Ree')]:
        for j,t in enumerate(items.split(),1):
            key='BHR'+table+'/'+str(j)
            domain=regime+'; '+conditions.get(t,'q='+t[-1] if 'at' in t else 'all')
            if t in ['P1','P2','A1+A1','PGL2']:v=prim('G2',set())
            elif t in ['A2','A2dual','U2','U2dual']:v=proj['G2',int(t[0]=='A')]
            elif t=='sub':sub(key,'G2',regime=domain);continue
            elif 'at' in t:v=ct('G2('+t[-1]+')')
            elif t=='J1':v=(1-F(30,120))/2
            elif t=='Ree':v=(1-F(54,27**2-1))/2
            else:
                row(key,'G2',t.split('p')[0],regime=domain,source_case=t);continue
            add(key,'G2',t,'22.1 or small table',v,regime=domain)
    # The five additional N1 entries require a graph automorphism.
    for t in ('Borel','T1','T2','T3','T6'):
        ROWS['BHR8.42/N1/'+t]=dict(group='G2',shape=t,method='outer novelty only')
    # BHR 8.51 / Kleidman. PG(L/U) and the two torus-extended
    # A2 types are distinct rows. No subfield of relative degree 3 is needed.
    for j,t in enumerate('P1 P2 G2 A1xA1@3 A2+T3 U2+T6 T12 T3^2 T6^2 sub A2 U2'.split(),1):
        k=f'BHR8.51/{j}'
        if t in ('P1','P2','A1xA1@3'):
            add(k,'3D4',t,'regular three rows',min(proj['3D4',3],F(29,100)))
        elif t=='G2':add(k,'3D4',t,'two cyclic rows',(F(12,13)+1-F(3,8))/4)
        elif t.startswith('T'):add(k,'3D4',t,'BF Theorem B',T)
        else:row(k,'3D4',t,regime={'sub':'prime degree other than 3','A2':'q=1 mod 3',
             'U2':'q=2 mod 3 and q>2'}.get(t,'all q>=3'))
    # Wilson's restatement of Malle, followed by Craven's correction.
    # Check weights directly in the chosen CHEVIE order, already matched
    # to the determinant polynomials by round2_exceptional.data_check().
    w=[x[0] for x in weyl('2F4')]
    assert w[3]==w[4]==F(1,12) and w[7]==F(1,6) and w[1]==w[5]==F(1,8)
    for j,t in enumerate('P_Sz P_GL2 SU3.2 PGU3.2 Szwr2 Sp4.2 T2^2 C+^2 C-^2 A+ A- sub'.split(),1):
        k=f'Malle/{j}'
        if j in (7,8,9,10,11):add(k,'2F4',t,'BF Theorem B',T,regime='q>8' if j==9 else 'q>=8')
        else:
            v=(w[3]+w[4])*F(12,13)
            v+=(w[1]+w[5])*F(4,5) if j in (3,4) else w[7]*F(6,7)
            add(k,'2F4',t,'22.3',v,regime='odd prime extension, including r=2' if j==12 else 'q>=8')
    for i in range(3):
        add('Craven4.11/'+str(i+1),'2F4','PGL2(13) at 8','Smith order 2184',exc('2F4',8,[2184]))

def parabolics():
    # Delete each node, classify every connected component by its arms.
    edges=[(1,3),(2,4),(3,4),(4,5),(5,6),(6,7),(7,8)]
    def adj(x):return {a+b-x for a,b in edges if x in (a,b)}
    for i in range(1,9):
        unseen=set(range(1,9))-{i}
        factors=[]
        while unseen:
            cc={min(unseen)}
            while True:
                nxt=cc|set.union(*(adj(x)&unseen for x in cc))
                if nxt==cc:break
                cc=nxt
            unseen-=cc
            branch=[x for x in cc if len(adj(x)&cc)==3]
            if not branch:tag='A'
            else:
                centre,=branch
                arms=[]
                for x in adj(centre)&cc:
                    prev=centre;size=1
                    while (adj(x)&cc)-{prev}:
                        prev,x=x,next(iter((adj(x)&cc)-{prev}));size+=1
                    arms.append(size)
                tag='D' if sorted(arms)[:2]==[1,1] else 'E'
            factors.append(tag+str(len(cc)))
        tag='+'.join(sorted(factors))
        assert tag==['D7','A7','A1+A6','A1+A2+A4','A3+A4','A2+D5','A1+E6','E7'][i-1]
        k='E8/P'+str(i)
        if tag=='E7':add(k,'E8',tag,'E7 plus split line',sim['E8','E7A1'])
        else:support(k,'E8',tag)

def e8():
    parabolics()
    # LSS Table 5.1, p.322, in order (expand both epsilon values).
    # SU5 and PGU5 have the same primitive support. A central or diagonal
    # prime from a quotient is included in the support of the covering order.
    L=['D8','E7A1','A8','U8','A2+E6','U2+2E6','A4+A4','U4+U4',
       'U4@2','U4@2','D4+D4','D4@2','trial+trial','trial@2',
       'A2+A2+A2+A2','U2+U2+U2+U2','U2@2+U2@2','U2@4','A1^8']
    for i,s in enumerate(L,1):
        key='LSS5.1/'+str(i)
        if s in ('D8','E7A1'):add(key,'E8',s,'simultaneous torus',sim['E8',s])
        elif s=='A1^8':support(key,'E8','+'.join(['A1']*8),regime='q>2')
        else:support(key,'E8',s,component={3:'2',4:'2',5:'2',6:'2',7:'4',8:'4',
              9:'SU5.4',10:'PGU5.4',11:'S3 x 2',12:'S3 x 2',13:'6',14:'6',
              15:'GL2(3)',16:'GL2(3)',17:'8',18:'8'}[i])
    # LSS Table 5.2, p.323. Verify the ten actual polynomials occur, then
    # overcheck all 112 classes, without any maximality or q filter.
    alltypes=[tuple(sorted(ds)) for _,ds,_ in weyl('E8')]
    for d in [1,2,5,3,4,30,12,15,10,6]:
        from math import gcd
        phi=sum(gcd(i,d)==1 for i in range(1,d+1))
        assert (d,)*(8//phi) in alltypes
        S={3,4,6,d}
        add('LSS5.2/'+str(d),'E8','Phi'+str(d),'Weyl component',prim('E8',S),
            regime={1:'q>=5',6:'q>2'}.get(d,'all'))
    for i,t in enumerate(alltypes,1):
        add('E8/Torus/'+str(i),'E8',t,'Weyl component',prim('E8',set(t)|{3,4,6}))
    # Check simultaneous unions, not just the separate components. Include
    # all signed cycles on the A and D factors, even inadmissible twists.
    for typ,k,signs in [('A1',8,['A1']),('A2',4,['A2','U2']),('A4',2,['A4','U4']),
                        ('D4',2,['D4','D4-','trial'])]:
        for i,part in enumerate(partitions(k)):
            for j,choices in enumerate(product(signs,repeat=len(part))):
                s='+'.join(f'{x}@{b}' for x,b in zip(choices,part,strict=True))
                support(f'E8/permuted/{typ}/{i}/{j}','E8',s)
    # BK (11), including the omitted F4 in characteristic 3. The Sym5 in
    # the commuting product contributes only 2,3,5.
    for i,(s,cond) in enumerate([('G2+F4','all'),('A1+G2+G2','p>=3'),('A1+G2@2','p>=3'),
       ('F4','p=3'),('A1+A2','p>=5'),('A1+U2','p>=5'),('C2','p>=5'),
       ('A1','p>=23'),('A1','p>=29'),('A1','p>=31'),('A1','p>=7, with S5')],1):
        support('BK11/'+str(i),'E8',s,regime=cond)
    sub('BK2.16g','E8')
    for i,t in enumerate(['local5','local2','Borovik'],1):row('BK9.5-6/'+str(i),'E8',t)
    for t in ['L3.3','U3.3','L3.4','U3.4','U3.8','Alt6','U4.2','Sz8']:
        row('BT7.3/'+t,'E8',t)
    # Independently enumerate the permitted parameters, including the
    # cross-characteristic list and the exceptional isomorphisms.
    P={q for q in range(4,2625) if is_prime_power(q)}
    assert P==set(AUT)
    for q in sorted(P):row('BT7.2/L2.'+str(q),'E8','L'+str(q))
    for q in (7,8,11,13,16,17,19,25,27,29,31,32,37,41,49,61):
        row('Lit1.0/L2.'+str(q),'E8','L'+str(q))
    for t in (['Alt'+str(n) for n in range(5,19)]+
       'M11 M12 J1 J2 J3 Th L3.3 L3.5 U3.3 U3.8 U4.2 Sp6.2 O8+.2 G2.3 trial.2 Tits Sz8 L4.3 L4.5 PSp4.5 Sz32'.split()):
        row('Lit1.0/'+t,'E8',t)

if __name__=='__main__':
    check_l2_orders()
    small()
    orders=fixed_rows()
    fields=subfields()
    proj=projection_checks()
    sim=templates()
    low_checks()
    craven()
    low_rank()
    e8()
    assert len(orders['E8'][0])==443
    outcomes=[(F(x['bound']),k) for k,x in ROWS.items() if 'bound' in x]
    print('Total entries including deliberate overchecks',len(ROWS),'with bounds',len(outcomes))
    assert len(ROWS)==1026 and len(outcomes)==1000
    print('Minimum including BF',min(outcomes),'minimum strictly above the target',min(z for z in outcomes if z[0]>T))
    assert [k for v,k in outcomes if v==T and k.startswith('CT/')] == ["CT/2F4(2)'/2^2.2^8:s3"]
    assert all('bound' in x or x['method']=='outer novelty only' for x in ROWS.values())
    (ROOT/'exceptional_inventory.json').write_text(json.dumps(ROWS,indent=2,ensure_ascii=False)+'\n',encoding='utf8')

