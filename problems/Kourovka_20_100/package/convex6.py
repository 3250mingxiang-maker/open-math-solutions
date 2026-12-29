"""Separate certificate for (43). Uses fixed affine bounds on lambda and
fixed z, plus convexity to test just the endpoints of each cut interval.
No imports from the main checker. All finite comparisons are rational.
"""
from fractions import Fraction as Q
from math import factorial

def up(x,n=2):
    assert x>=0
    a,b=0,10**6
    while Q(b,10**6)**n < x:b*=2
    den=x.denominator
    goal=x.numerator*10**(6*n)
    while b-a>1:
        c=(a+b)//2
        if c**n*den<goal:a=c
        else:b=c
    result=Q(b,10**6)
    assert result**n>=x
    return result

# top in thousandths, k,r, slope and offset for L, z, two deletion
# thresholds and two expansion constants (last 5 all in thousandths).
rows=[
 (600,17,20,'.54','.035',932,180,300,46,46),
 (700,15,18,'.60','-.002',918,180,300,63,63),
 (760,14,18,'.60','-.005',913,180,300,70,70),
 (800,13,16,'.61','-.018',895,200,280,80,80),
 (840,12,16,'.78','-.156',889,200,280,93,93),
 (870,11,16,'1.12','-.444',884,180,180,121,108),
 (900,10,14,'1.54','-.811',859,180,180,136,114),
 (915,9,14,'1.95','-1.18',854,180,180,146,119),
 (920,9,14,'0','.606',851,180,180,146,119),
 (930,9,14,'0','.606',844,180,180,150,122),
 (940,9,14,'0','.606',836,180,180,160,128),
 (955,9,14,'0','.610',818,180,180,165,137)]
def th(x):return Q(x,1000)
LOGS=[(Q(j,20),sum(Q(j,20)**i/factorial(i) for i in range(41))) for j in range(200,232)]
# Fixed maximum path lengths in the two directions. Each tuple represents
# the three pairs in the row, in the order backward, forward.
lengths={
 600:(132,25,164,31,233,38), 700:(98,25,118,30,160,36),
 760:(93,29,117,36,177,51), 800:(84,29,106,36,163,53),
 840:(74,28,95,35,149,55), 870:(59,24,71,28,98,36),
 900:(55,24,69,30,102,43), 915:(54,25,68,32,108,53),
 920:(54,25,68,32,108,53), 930:(54,26,68,32,105,51),
 940:(52,25,64,31,91,43), 955:(52,27,63,33,90,44)}

def path_lengths(top,h,H):
    # No grid rounding here. Verify fixed lengths, without searching for
    # budgets. Test all steps, even if a budget ends with unused steps.
    cap=Q(top,1000-top)
    D=max(6146,65536/cap)
    total=0
    for j,batch in enumerate((12,9,4)):
        p=th(batch)
        G,J=lengths[top][2*j:2*j+2]
        def gain(t,level):
            g=th(level)-p-Q(2*total+11+t)/D
            assert g>0
            return g
        gain(0,h)
        for glob in [True,False]:
            value=p/cap if glob else Q(0)
            for step in (range(1,G) if glob else range(G,G+J)):
                early=value<th(360)
                b=h if early else H
                delta=gain(step,b)
                add=delta*value if glob else delta*max(1/cap,value)
                value=min(value+add,th(360) if early else th(501))
            assert value>=th(501),(top,j,glob)
        total+=G+J
    return total
def check(i,k,r,L,z,rf,rb,h,H):
    low=th(i);high=th(i+1);q=1-high
    N=int(max(Q(65536)/high,Q(6146)/(1-low)))
    D=int(max(Q(6146),65536*q/high))
    w=next(b for b,y in LOGS if 2*y>N+1)
    e=((Q(46,100)*(w+Q(3,2))+Q(27,100))*up(Q(N+1))+1)/N
    # Power mean in the form used by the Lean inequality
    K=high/(q*L**2)
    n=r-3
    b=n*z/(n+1)
    assert (K-1)*b**(n+1)<=n*(1-z),(i,'mean',float(K))
    R=z*L
    s=up(e**2/q)
    a1=min(up((1-low)*L**2),up(high*((1-low)*L**2+e)))
    a2=up(2*e**2*(1-R)/low)
    a3=(high-q*R+up(2*e**2*(1-q*R/high)/q))/k
    hess=2*(k+3)*(r-1)*(high+up(e**2/low))*up(K,n)/(D*L)
    hess*=(1+up(Q(N),r-2)*2*(k+1)/(N*q*L))**(r-2)
    gap=R-s-a1-a2-a3-Q(3*(k-1),D)-hess
    assert gap>0,(i,'moment',float(gap))
    def margins(t,rev,cut):
        x=1-t if rev else t
        common=low-cut/(1-t)
        old=common-up(L**2*(high**2+(1-low)/(x*(1-x))))
        new=common-up(e**2*(1/x-low)/q)-up(high*(L**2+e/q)*(1-low*x)/(1-x))
        return old,new
    tight=1
    for rev,t in enumerate((rf,rb)):
        assert rf+rb<=th(480) and t<=th(360) and (h==H or 2*t<=th(360))
        for u,v,cut in [(t,th(360),h),(th(360),max(2*t,th(501)),H)]:
            old,new=margins(u,rev,cut)
            old2,new2=margins(v,rev,cut)
            margin=min(old,old2)
            if high*max((1-u if rev else u),(1-v if rev else v))<=Q(3,4):
                margin=max(margin,min(new,new2))
            assert margin>=0,(i,'cut',rev,float(u),float(v),float(margin))
            tight=min(tight,margin)
    return gap,tight
def verify():
    i=399
    for top,k,r,slope,offset,z,rf,rb,h,H in rows:
        results=[]
        assert 399<=i<top<=955 and r>=6 and r%2==0 and k>=2
        for j in range(i,top):
            L=Q(slope)*th(j+1)+Q(offset)
            assert 0<L<1 and 0<z<1000
            results.append(check(j,k,r,L,*map(th,(z,rf,rb,h,H))))
        print('PASS interval',i,top,'minimum margins x 10^6',*[int(min(vals)*10**6) for vals in zip(*results)],'length',path_lengths(top,h,H),flush=True)
        i=top
    assert i==955
    print('PASS independent moment and convex endpoint tests, densities .399 to .955')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify()
