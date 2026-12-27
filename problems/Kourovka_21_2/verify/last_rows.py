"""The symplectic and remaining orthogonal cases. Run after classical.py."""
from functools import lru_cache
from collections import Counter
from math import gcd, prod, factorial
from pathlib import Path
import json
from sympy import primerange, totient
from classical import row_for
from families import cyclo
from two_levels import typed_rows, has, transport, LIMIT
from explore import fac, order, load
from simple_orders import SPORADIC

phi=lru_cache(None)(lambda e:int(totient(e)))
has=lru_cache(None)(has)


def blocks(kind,n):
    l=n if kind=='BC' else n-1
    pairs=[2*i for i in range(n//2+1,l+1)]+[i for i in range(n//2+1,l+1) if i%2]
    if kind=='D+':pairs.append(n)
    return sorted(pairs)


def primitive(e,q):
    value=cyclo(e,q)
    return value//gcd(e,value)


def h_for(kind,n):
    if kind=='D+':return 2*(n-1)
    return n if n%2 else 2*n


def itr():
    for kind in ('BC','D+'):
        for n in range(3 if kind=='BC' else 4,160,1 if kind=='BC' else 2):
            yield kind,n


def constants(kind,n):
    ell=n if kind=='BC' else n-1
    h=h_for(kind,n)
    B=blocks(kind,n)
    top=[2*ell]+([ell] if ell%2 else [])
    assert len(B)>=3 and len(B)==len(set(B)) and set(top)<=set(B)
    mult={e:(2 if kind=='D+' and e==n else 1) for e in B}
    W={e:mult[e]*phi(e) for e in B}
    # Worst single nondefining prime part <= alpha*(q+1)^n
    alpha=2**(n+fac(factorial(n))[2]-(1 if kind=='BC' else 0))
    return ell,h,B,top,mult,W,alpha


def power_checks(kind,n,q,exact=False,detail=False):
    """For a general lower endpoint q use (q-1)^phi(i)/i. For smaller individual
    fields compute the entire primitive part exactly. Return any failed bound."""
    ell,h,B,top,mult,W,alpha=constants(kind,n)
    bad=set()
    if q**(ell-1)<=2*(2*n+1) or q**h<=1440:bad.add('exponent')
    if len(B)<5 and q**(h-1)<=8*(2*n+1)*(2*n*n+n)*(q.bit_length()):bad.add('L2')
    if exact:
        parts={e:primitive(e,q)**mult[e] for e in B}
        assert min(parts.values())>1
        numer=prod(parts.values())
        denom=1
        if q%2==0:alpha=2**(n-1)
    else:
        parts={e:(q-1)**W[e] for e in B}
        numer=prod(parts.values())
        denom=prod(e**mult[e] for e in B)
    total=sum(W.values())
    biggest=max(W.values())
    assert all(e>=3 and W[e]<=n for e in B)
    for omit in B:
        den=denom if exact else denom//omit**mult[omit]
        num=numer//parts[omit]
        w=total-W[omit]
        # At rank four the product at indices 3 and 6 has a sharper bound.
        if not (n==4 and omit in (4,8)):
            assert w>n
            if num<=den*q**n:bad.add('p-free')
        if omit in top:continue
        kept=max(W[e] for e in B if e!=omit)
        assert 3*(h+w)-8*kept>=3 and 3*(h+w)-5*n>=3
        lower3=(num*q**h)**3
        # Characteristic of T inside a retained block or outside all of them.
        C=(q+1)**kept
        if lower3<=(4*C.bit_length()*den)**3*C**8:bad.add('inside')
        C=alpha*(q+1)**n
        if lower3<=(4*C.bit_length()*den)**3*C**5:bad.add('outside')
    return bad


def field_checks(stats):
    thresholds={}
    for kind,n in itr():
        S=row_for(kind,n)
        l,h,B,top,mult,W,alpha=constants(kind,n)
        for e in B:
            if 6%e==0:assert S.size(2**(6//e))<=LIMIT
        # Check for exceptions when an element at the top could be removed
        # by a field automorphism. The large order threshold also implies q^l>1.
        q=2
        while power_checks(kind,n,q):
            q*=2
            assert q<=65536,(kind,n,q)
        thresholds[S.name]=q
        stats['rows']+=1
        for p in primerange(2,q):
            u=p
            while u<q:
                if S.size(u)>LIMIT:
                    stats['individual_fields']+=1
                    bad=power_checks(kind,n,u,True)
                    if bad:
                        print('individual failure',kind,n,u,bad,flush=True)
                        stats['failed_fields']+=1
                u*=p
    print('Largest generic threshold:',max(thresholds.values()),dict(stats),flush=True)
    return thresholds


def alternate(stats):
    # h>=n. The proof bounds p by 19 and m by 3*n*(4+f*ceil(log2 p)).
    for kind,n in itr():
        S=row_for(kind,n)
        h=h_for(kind,n)
        e=S.D
        for p in primerange(2,20):
            w=max(4,p)
            c=(p-1).bit_length()
            f=1
            while True:
                mmax=3*n*(4+f*c)
                if p**(f*phi(e))>4*e*mmax**w and p**phi(e)*(4+f*c)**w>(4+(f+1)*c)**w:
                    break
                q=p**f
                N=S.size(q)
                if N>LIMIT:
                    stats['alt_fields']+=1
                    m=max(7,(p-1)*f*h+1)
                    # v_p(m!) >= fh, and r > m-w, so every primitive divisor
                    # has exponent one in m! once m>=2w.
                    minorder=factorial(m)//2
                    while N%minorder==0:
                        assert m>=2*w
                        assert prod(range(m-w+1,m+1))%primitive(e,q)!=0,(S.name,p,f,m)
                        m+=1
                        minorder*=m
                f+=1
                assert f<1000
    print('Alternating comparisons:',stats['alt_fields'],flush=True)


def sporadic_checks(stats):
    db,_=load(28,32)
    for group in SPORADIC+["2F4(2)'"]:
        t=order(db[group])
        for p,v in fac(2*t).items():
            for kind,n in itr():
                h=h_for(kind,n)
                for f in range(1,v//h+1):
                    q=p**f
                    N=row_for(kind,n).size(q)
                    if N<=LIMIT:continue
                    stats['sporadic_inputs']+=1
                    if N%t:continue
                    # X lies between T and Aut(T), so every high block but
                    # at most one must divide twice its order.
                    l,h,B,top,mult,W,alpha=constants(kind,n)
                    missing=[e for e in B if (2*t)%(primitive(e,q)**mult[e])]
                    assert len(missing)>1 or set(missing)&set(top),(group,kind,n,q)
    print('Sporadic comparisons:',stats['sporadic_inputs'],flush=True)


def same_char(stats):
    ts=typed_rows()
    valid={T.name:tuple(j for j in range(3,T.D+1) if has(T,j)) for T in ts}
    supports={s:{1,2,*v} for s,v in valid.items()}
    for kind,n in itr():
        S=row_for(kind,n)
        l,h,B,top,mult,W,alpha=constants(kind,n)
        assert 4*S.nu%S.D==0 and 2*S.nu<=159*S.D
        for f in range(1,24//S.D+1):
            d=f*S.D
            for p in primerange(2,13):
                if p**d>(3*d)**4 or S.size(p**f)<=LIMIT:continue
                stats['strict_inputs']+=1
                for T in ts:
                    if d%T.D:continue
                    b=d//T.D
                    g=f*S.nu-b*T.nu
                    if g<0:continue
                    assert not g%d or p**(g%d)>6*b,(S.name,p,f,T.name)
        left=[]
        for T in ts:
            if S.nu*T.D<T.nu*S.D or (S.nu*T.D-T.nu*S.D)%(S.D*T.D):continue
            stats['ratio_pairs']+=1
            miss=[e for e in B if e*T.D>=S.D and transport(e,T.D,S.D) not in supports[T.name]]
            if len(miss)>1 or set(miss)&set(top):continue
            b0=S.D//gcd(S.D,T.D)
            if any(b0*j>6 and transport(j,S.D,T.D) not in supports[S.name] for j in valid[T.name]):continue
            if S.name!=T.name:left.append(T.name)
        expect=[]
        if kind=='D+':
            expect=['L'+str(n-1)]
            if n==4: expect+=['S4','2F4','G2','3D4','F4']
        if kind=='BC' and n==3:expect=['L2','Sz']
        if kind=='BC' and n==9:expect=['E7']
        assert sorted(left)==sorted(expect),(S.name,left)
        stats['distinct_residual']+=len(left)
    print('Same characteristic pairs:',stats['ratio_pairs'],'residual:',stats['distinct_residual'])


def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    assert json.loads(Path('classical.json').read_text('utf8'))['limit']>=LIMIT
    stats=Counter()
    thresholds=field_checks(stats)
    alternate(stats)
    sporadic_checks(stats)
    same_char(stats)
    assert not stats['failed_fields']
    Path('last_rows.json').write_text(json.dumps(dict(counts=stats,thresholds=thresholds),indent=2),
                                      encoding='utf8')
    print('All remaining row checks passed.')


if __name__=='__main__':main()
