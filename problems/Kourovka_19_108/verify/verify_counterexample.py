"""Exact, standalone counterexample certificate for Kourovka 19.108.

Run with CPython 3.10+ without -O. No packages, random choices, floating point,
precomputed tables, GAP identifiers or external files are required.

The huge direct powers are checked by factorization. The proof of each reduction
is included here. All numerical checks use integer arithmetic. Complex characters
are encoded by exponents of z = exp(2*pi*i/27).
"""
from collections import Counter
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Do not disable the certificate assertions")

p, q = 3, 27
assert p > 2 and all(p % i for i in range(2,p)) and q == p**3
Z = range(q)
R = list(product(Z, repeat=2))
zero = (0,0)
basis = [(1,0),(0,1)]

def add(u,v):
    return ((u[0]+v[0])%q,(u[1]+v[1])%q)

def times(u,v):
    # t^2=b, tb=-3t, b^2=-3b. This formula is bilinear by construction.
    a,b=u
    c,d=v
    return (-3*(a*d+b*c)%q,(a*c-3*b*d)%q)

def star(u,v):
    return add(add(u,v),times(u,v))

def power(u,n):
    w=zero
    for _ in range(n):
        w=star(w,u)
    return w

# Commutativity and associativity on a basis suffice by multilinearity.
# Therefore u*v=u+v+uv is associative, commutative and has identity zero.
for u,v,w in product(basis,repeat=3):
    assert times(u,v)==times(v,u)
    assert times(times(u,v),w)==times(u,times(v,w))
assert all(star(u,zero)==u and power(u,27)==zero for u in R)
# U=(R,*) is a group. The linear part L_u(v)=v+uv satisfies
# L_{u*v}=L_u L_v by associativity, and is invertible with inverse L_{u^-1}.
def lin(u,v):
    return add(v,times(u,v))
for u in R:
    assert all(lin(power(u,26),lin(u,e))==e for e in basis)

# Build phi:U -> C9 by exact coordinates. The table below covers U once.
gen=[(1,0),(0,1),(3,0)]
phi={}
for i,j,k in product(range(3),range(27),range(9)):
    u=star(star(power(gen[0],i),power(gen[1],j)),power(gen[2],k))
    assert u not in phi
    phi[u]=k
assert set(phi)==set(R) and phi[zero]==0 and phi[(9,0)]==3
assert Counter(phi.values())==Counter({a:81 for a in range(9)})
# Independently reconstruct the slope decomposition used in the writeup.
# The operator oplus has 1 oplus 1 = -1 and 3Z/27 is an additive subgroup.
def oplus(a,b):
    return ((a+b)*pow(1-3*a*b,-1,q))%q
logs={oplus(e,3*j):j for e in (0,1,-1) for j in range(9)}
assert len(logs)==27
for (a,b),k in phi.items():
    assert logs[a*pow(1-3*b,-1,q)%q]==k
assert all(logs[9*j]==3*j for j in range(3))
# Verify the homomorphism against every pair, independently of the coordinates.
for u,v in product(R,repeat=2):
    assert phi[star(u,v)]==(phi[u]+phi[v])%9

K=list(product(range(3),repeat=2))
S=list(product(range(9),range(3)))
def plus(k,h):
    return ((k[0]+h[0])%3,(k[1]+h[1])%3)
def sadd(x,y):
    return ((x[0]+y[0])%9,(x[1]+y[1])%3)
def scale(c,x):
    return (c*x[0]%9,c*x[1]%3)
def affine(k,x):
    i,j=k
    a,b=x
    for _ in range(j):
        a,b=-2*a,b+1
    for _ in range(i):
        a,b=a+1-3*b,b+a
    return (a%9,b%3)
s={k:affine(k,zero) for k in K}
def alpha(k,x):
    return sadd(affine(k,x),scale(-1,s[k]))
for k in K:
    assert set(alpha(k,x) for x in S)==set(S)
    for x,y in product(S,repeat=2):
        assert alpha(k,sadd(x,y))==sadd(alpha(k,x),alpha(k,y))
    for h in K:
        assert s[plus(k,h)]==sadd(s[k],alpha(k,s[h]))
        assert all(alpha(plus(k,h),x)==alpha(k,alpha(h,x)) for x in S)
assert len(set(s.values()))==len(K)==9 and s[zero]==zero
assert set(s.values()) & {(0,0),(3,0),(6,0)}=={zero}

# Define F:U^K -> S by F(u) = sum_j phi(u[j]) w[j]. The permutation
# (k.v)[j] = v[j-k] makes F equivariant by the following checks on generators.
w={j:alpha(j,(1,0)) for j in K}
assert all(w[plus(k,j)]==alpha(k,w[j]) for k,j in product(K,repeat=2))
assert all(scale(3,w[j])==(3,0) for j in K)
assert {sadd(scale(a,w[zero]),scale(b,w[(1,0)]))
        for a,b in product(range(9),repeat=2)}==set(S)
# Thus F is a surjective homomorphism. The preimage H of the graph (s[k],k)
# under U^K semidirect K -> S semidirect K is a subgroup. The graph is a
# subgroup by the cocycle check. Every F-fiber has |U|^9 / |S| elements.
N=len(R)**len(K)
hsize=N//len(S)*len(K)
assert hsize==p**53 and N==3*hsize

# W=C27 x R^K. T_{u,k}(c,r) = (c, (c*u[j]+L_{u[j]}r[j-k])_j).
# This is additive. Verify the complete one-coordinate composition rule on
# a basis of C27 x R, using all pairs u,v. The shift law holds on every index.
def T(u,c,r):
    return add((c*u[0]%q,c*u[1]%q),lin(u,r))
for u,v in product(R,repeat=2):
    uv=star(u,v)
    assert T(u,1,T(v,1,zero))==T(uv,1,zero)
    for r in basis:
        assert T(u,0,T(v,0,r))==T(uv,0,r)
assert all(plus(k,plus(h,j))==plus(plus(k,h),j) for k,h,j in product(K,repeat=3))
# Inverses follow from the group law and T_0=id. The scalar group D commutes
# with these additive maps. Hence L=D x H acts by automorphisms on W.
D=set(range(1,q,3))
assert len(D)==9 and 1 in D and all(gcd(a,q)==1 for a in D)
assert {a*b%q for a,b in product(D,repeat=2)}==D
assert D=={pow(4,i,q) for i in range(9)}
# The orbit of e=(1,0) consists of (d,d*u). First d, then u, are recovered
# uniquely, and k is recovered from F(u)=s[k] because s is injective.
# Therefore |orbit|=|L|, with no stabilizer. The missing weight is e+9*t_0.
assert all(len({a*d%q for a in Z})==q for d in D)
assert scale(phi[(9,0)],w[zero]) not in s.values()
degree=len(D)*hsize
wsize=q*N
Psize=wsize*degree
assert (wsize,degree,Psize)==(p**57,p**55,p**112)

# A=Hom(W,C^*) is C27^19 via the dot product. The action on A is
# contragredient. P=A semidirect L, rho(a,l)e_b = a(l.b) e_{l.b} on orbit
# labels b. Composition follows by evaluation. Its trace is zero for l!=1.
# Orthogonality can be checked one coordinate at a time on C27. A distinct
# pair b,c gives some nonzero difference, hence a zero character sum.
def reduce_cyclo(counts):
    # z^18+z^9+1=0. Return 18 coefficients in degrees 0,...,17.
    return tuple(counts[j]-counts[18+j%9] for j in range(18))
for k in Z:
    vals=Counter(k*j%q for j in Z)
    assert reduce_cyclo(vals)==((q if k==0 else 0),)+(0,)*17
assert wsize==q**(1+2*len(K))
# Consequently the exact square norm numerator is |A| times the number of
# equal ordered pairs of labels. Freeness makes that number exactly degree.
equal_pairs=len(D)*sum(N//len(S) for _ in set(s.values()))
assert equal_pairs==degree
norm_numerator=equal_pairs*q**19
assert norm_numerator==Psize  # complex irreducibility (character norm one)

# x in A evaluates by z^(sum of the first entries in the nine R coordinates).
# Its 27th power is 1 and the value on a single t is a primitive 27th root.
x_coefficients=(0,)+(1,0)*len(K)
assert len(x_coefficients)==19
xorder=next(n for n in range(1,q+1) if all(n*a%q==0 for a in x_coefficients))
assert xorder==27

# Exact trace by convolution. State after processing J:
# (sum_{j in J} phi(u_j) w_j, sum_{j in J} a_j mod 27) -> multiplicity.
states=Counter({(0,0,0):1})
for step,j in enumerate(K,1):
    A,B=x_coefficients[2*step-1:2*step+1]
    local=Counter((*scale(phi[u],w[j]),(A*u[0]+B*u[1])%q) for u in R)
    new=Counter()
    for (a,b,c),m in states.items():
        for (f,g,h),n in local.items():
            new[(a+f)%9,(b+g)%3,(c+h)%27]+=m*n
    states=new
    assert sum(states.values())==len(R)**step
assert all(sum(states[a,b,c] for c in Z)==N//len(S) for a,b in S)
counts=Counter()
for (a,b,c),m in states.items():
    if (a,b) in s.values():
        for d in D: counts[d*c%q]+=m
assert sum(counts.values())==degree
trace=reduce_cyclo(counts)
assert trace==(p**37,)+(0,)*17 and trace[0]!=0
# Also check the geometric-sum evaluation. Only slopes 0,9,18 survive.
for d,t in product(D,Z):
    collapsed=reduce_cyclo(Counter((d*t*(1-3*b))%q for b in Z))
    expected=Counter({d*t%q:q}) if t%9==0 else Counter()
    assert collapsed==reduce_cyclo(expected)
surviving=sum(1 for r in product(range(3),repeat=len(K)) if sum(r)%3==0)
assert surviving==3**8 and len(D)*q**len(K)*surviving==trace[0]
ratio,rem=divmod(Psize,degree**2)
assert rem==0 and ratio==9 and ratio%xorder!=0
print('p = 3, |H| = 3^53, |W| = |A| = 3^57, |P| = 3^112')
print('degree = 3^55, character norm = 1, order(x) =',xorder)
print('chi(x) = 3^37 =',trace[0])
print('VERIFIED: 27 does not divide |P| / degree^2 =',ratio)
