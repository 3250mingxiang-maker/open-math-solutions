# Supporting lemmas for the corrected argument

The notation follows [the main argument](solution.md). All groups considered below are finite.

## 1. A coclique and a single chief factor

Here is an independent proof of the part of [Gorshkov–Staroletov, Lemmas 9–10](https://arxiv.org/pdf/1804.00922#page=3) used in large rank. Write $\pi(Y)$ for the prime divisors of $|Y|$.

First let $A\le B$ both be normal in $Y$. Three distinct primes $r,s,t$ dividing $|A|,|B/A|,|Y/B|$, respectively, cannot form a coclique in $Y$. To see this, take $R\in\mathrm{Syl}_r(A)$ and $H=N_Y(R)$. The Frattini argument gives $Y=AH$. Thus $H\cap B$ maps onto $B/A$ and $H/(H\cap B)\simeq Y/B$. Take $P\in\mathrm{Syl}_s(H\cap B)$. The same argument in $H$ shows $N_H(P)$ maps onto $Y/B$. By Cauchy it contains some element $x$ of order $t$. We require no assertion about the order of its image.

Suppose the three mixed orders are absent. Put $V=\Omega_1(Z(R))$ and $E=\Omega_1(Z(P))$, the subgroups in the respective centers killed by $r$ and by $s$. Both are nonzero elementary abelian groups. Each nonidentity element of $E$ acts on $V$ without a nonzero fixed vector. The element $x$ acts in the same way on $E$ and on $V$. Indeed any prohibited fixed point would give commuting elements of the indicated prime orders. Extend scalars on $V$ to an algebraic closure of $\mathbb F_r$. Since $r\ne s$, the commuting matrices for $E$ are simultaneously diagonalizable. No fixed-vector dimension for an individual matrix changes under this extension. Every weight character of $E$ is therefore faithful. In particular $E$ is cyclic of order $s$. Conjugation by $x$ induces an automorphism of $E$ of order $t$, so the orbit of each weight has size $t$. A nonzero vector in one weight space and its first $t-1$ translates under $x$ lie in distinct weight spaces. Their sum is nonzero and fixed by $x$, a contradiction.

Now fix a coclique $\rho$ of size at least three in $Y$. In a chief series, some factor $A/B$ contains at least two of its primes. Otherwise choose three distinct layers and use the preceding result, cutting the series immediately after the first and second of those layers. This chief factor is a single nonabelian simple group $T$, since separate direct factors would yield a forbidden mixed order. Let $K/B=C_{Y/B}(A/B)$. Thus $Y/K=X$ is almost simple with socle $T$ and $X/T$ is solvable by Schreier's theorem.

For any coclique $\sigma$ of size at least three meeting $\pi(T)$, at most one of its primes divides $|K|[X:T]$. If two do, we may choose distinct $r,s,t\in\sigma$ with $r,s\mid |K|[X:T]$ and $t\mid |T|$. For three or more primes in $\pi(T)$ choose $t$ last. For two in $\pi(T)$ choose one outside it as $r$, another divisor of the product as $s$, and then $t$. For one in $\pi(T)$ take two outside it.

* If $r,s$ both divide $[X:T]$, use a chief series of the solvable group $X/T$ to put them in distinct layers above $T$. This violates the three-layer result. If one divides $|K|$ and the other $[X:T]$, apply the result with $K$ and the preimage of $T$ in $Y$.
* Hence both divide $|K|$. Two different chief layers inside $K$ carrying $r,s$ would again violate the result with $t$ above $K$. There is a chief factor $U/V$ inside $K$ carrying both, necessarily a single nonabelian simple group $L$. Work modulo $V$. Let $J$ be the preimage of $T$ in $Y/V$, and $D$ the last term of the derived series of $J$. It is perfect and maps onto $T$ because $T$ is perfect. Its action on $L$ is inner, since $\operatorname{Out}(L)$ is solvable. Correct each element of $D$ by an element of $L$ inducing the inverse inner action. This preserves the image in $T$, as $L\le K/V$. Consequently $C_J(L)$ maps onto $T$. It contains an element of order $t$, which commutes with an element of order $r$ in $L$. The resulting order $rt$ in $Y/V$ also occurs in $Y$, impossible.

This proves the full-multiplicity statement. The proof allows $K$ to be nonsolvable and allows isomorphic simple groups in other chief factors. In the large-rank application take one transversal of the high blocks. At least two of its primes belong to $T$, so the result applied to the transversal itself puts all but at most one in $T$ with full multiplicity. If two different blocks each have an offending prime, take those two primes and a prime of $T$ from a third block. The new coclique contradicts the statement just proved.

When the **solvable radical** is needed, we use separately [Vasil'ev, Lemma 2.1(i)–(ii)](https://arxiv.org/pdf/1405.4374#page=10). Its hypotheses are $t(Y)\ge3$ and $t(2,Y)\ge2$. Its alternative in (iii) does not restrict (i) or (ii).

## 2. Primitive primes and changes of field

For a prime $p$ and $d\ge3$, a prime $r$ of multiplicative order $d$ for $p$ exists unless $(p,d)=(2,6)$, by [Zsigmondy's theorem](https://arxiv.org/pdf/1405.4374#page=4). Such an $r$ is odd and $r\ge d+1$. We use ordinary multiplicative order at odd primes. There is no invocation at exponent two. In that exponent the usual primitive-prime statement has the $p+1$ power-of-two exception. The signed parameter in a unitary group is handled by changing lengths.

In every comparison of $D$ for $S$ with $D'$ for $T$, the larger of two unequal exponents is at least $fD$ and $fD\ge3$. In the low families with $p=2$ the large-field cutoffs give $fD>6$. In the two classical comparisons with $p=2$ and $fD\le6$ the only possible parameters are below the finite order cutoff. Indeed $D\ge4$ here, so $f=1$ and $D\le6$. These cases have $n\le6$ and $N<2^{79}$. In large rank $D\ge160$. Thus for a strict inequality between $bD'$ and $fD$ the larger exponent always has a primitive prime. The field itself can be large with $f=1$ and $D\le6$, but then $p$ is odd.

At an exponent $h\ge3$ allowed by the order factors at parameter $u=p^b$, a prime of order $bh$ for $p$ has order $h$ for $u$. It divides a numerator factor and cannot divide a simple central divisor, whose prime divisors lie over $u-1,u+1$ or 2. At $D'=2$ the only type used is $L_2$, with central divisor dividing 2. The equality $bD'=fD$ fixes the ratio of field exponents. Explicitly, let $f=Fv$, $b=Hv$ with $F=D'/\gcd(D,D')$ and $H=D/\gcd(D,D')$. A prime of order $fe$ for $p$ has order $Fe/\gcd(Fe,H)$ for $u$. In the reverse direction the order is $Hi/\gcd(Hi,F)$ for $q$ from order $bi$ for $p$. This explains the reduced numerators used in both computations. An index 1 or 2 is always allowed in the code. In the reverse direction the test is applied only at actual supported indices $i\ge3$ with $Hi>6$.

For the two final comparisons, $d=fD\ge4$, and a nonzero difference of the relevant quarter-integers, or its nonzero fractional part, gives at least $d/4$ in the exponent when positive. Since $b\le d/2$, a contribution to the outer index requiring $p^{d/4}\le6b$ implies $p^d\le(3d)^4$. The function $(3d)^{4/d}$ decreases for $d\ge4$ and equals 12 at 4. Also $2^{25}>75^4$ and $2(d/(d+1))^4>1$ for $d\ge25$. This proves both cutoffs without rounding.


## 3. Details on the order estimates

Write $M=u^{\nu'}$ for the defining part of a simple group of Lie type, excluding the Tits group. The projective order is the numerator divided by $z$, with $|\operatorname{Out}(T)|=z$ times a factor at most $6b$, for $u=\ell^b$. Here $z$ is prime to $\ell$. The factors are given in [Byott, Tables 1–4](https://nyjm.albany.edu/j/2015/21-40v.pdf#page=11), with the exceptional names and parameters specified in [the supplement](supplement.md#simple-names-and-outer-factors). In particular exclude $\mathrm{PSp}_4(2)$ from the simple list and include $\mathrm{PSp}_8(2)$. Triality of order three in the twisted family refers to $^3D_4$.

For $|\operatorname{Out}(T)|\le4\log_2 M$, it suffices to check the coefficient of $b$ is at most $4\nu'$, since $\log_2u\ge b$. For linear and unitary degree $m\ge3$ the coefficient is at most $2m$, for $L_2$ at most 2, for symplectic and odd orthogonal groups at most 4, and for even orthogonal groups at most 24 with $\nu'\ge12$. The exceptional rows have coefficient at most 6 and $\nu'\ge2$. The order bound $|T|\le M^{8/3}$ outside $L_2$ follows by comparing total degrees with $8\nu'/3$. In classical groups the product correction is at most one, by pairing each positive unitary correction with the preceding negative correction and using the factor $1-u^{-2}$ in type $D^-$. For Suzuki the correction is $(1-u^{-1})(1+u^{-2})<1$. The remaining exceptional rows have at least one full degree to spare and correction below 2, as follows directly from the factors. For $L_2$ use $|T|<M^3$.

For (10) of [the two-prime argument](two_levels.md), let $m'$ be the order degree minus $2\nu'$. If $\nu'/2-m'\ge1$, the nondefining product after restoring the central divisor is at most $2u^{\nu'+m'}$ and $6b\le6u$ suffices. In triality use $1+u^{-4}+u^{-8}\le(1+u^{-4})(1+u^{-8})$. The remaining rows are $L_2$, linear and unitary degrees 3 and 4, symplectic rank two, Suzuki and small Ree. For the first, $b\le2\sqrt u$ and $2(u+1)\le3u$ suffice. For degrees 3 and 4 the bound $2b[2(u+1)]^{m'}\le2u(3u)^{m'}$ is at most $16u^{3\nu'/2}$, already at $u=2$. For symplectic rank two take $u\ge3$ and $2u[4(u+1)]^2\le16u^6$. For Suzuki use $u+\sqrt{2u}+1\le2u$ for $u\ge8$ and the coprime torus factors. For small Ree the two factors $u+1,u^2-u+1$ are coprime because $3\mid u$, and $\gcd(u-1,u^3+1)=2$. At 2, $2(u+1)\le u^2+1$ for $u\ge3$. These give (10).

Finally $v_\ell(k!)<k/(\ell-1)$ for $k\ge1$ by the geometric series, so $(k!)_\ell\le2^k$ using $\ell\le2^{\ell-1}$. For the sharper $2^{k-1}$ bound use $v_\ell(k!)=(k-s_\ell(k))/(\ell-1)$, where $s_\ell$ denotes the base-$\ell$ digit sum.

## 4. Separation and the low-family inequalities

Use [Vasil'ev–Vdovin, revised Lemmas 1.2–1.5 and Propositions 3.1–3.3](https://arxiv.org/pdf/math/0506294) with [the later Lemmas 2.6 and 2.8 and Propositions 2.7 and 2.9](https://old.math.nsc.ru/~vdovin/Papers/2012/vasvdov.pdf#page=8). Here are the torus checks behind the column $R$ of [the low-family argument](families.md). A nondefining mixed order is semisimple, hence its two prime divisors must appear in a common torus order. Characteristic edges are excluded by the indicated propositions. Write $k_i$ for the full primitive part of $q^i-1$.

* In degree three the sole supporting partition is $(3)$. The projective torus order is $k_3$ or $k_6$. In symplectic rank two a negative part of length two is required and the order is $k_4$. In $G_2$, choose the sign with $3\nmid q^2\pm q+1$. An odd prime there has order 3 or 6 as appropriate, and the only supporting torus has precisely that order polynomial.
* In Suzuki the two factors $q\pm\sqrt{2q}+1$ multiply to $k_4$. In small Ree the factors $q\pm\sqrt{3q}+1$ multiply to $k_6$. In large Ree the two factors $q^2+q+1\pm(q+1)\sqrt{2q}$ multiply to $k_{12}$ and are the isolated torus types numbered 5 and 6. The exceptional common divisor 3 of types 2 and 4 does not enter. In triality and $F_4$ only the torus of order $\Phi_{12}$ supports index 12.
* For $E_6$ and $^2E_6$ the supporting torus has order $k_9$ and $k_{18}$, respectively. The possible single 3 in the numerator is exactly the central divisor. In $E_8$ at indices 15, 24 and 30 the supporting tori have precisely the respective cyclotomic orders. A nonprimitive prime at index $i>2$ would require $i=\operatorname{ord}_r(q)r^j$ for odd $r$ and $j>0$, or a power of two for $r=2$. None is possible at those three indices. Index 20 is used for characteristic nonadjacency of primitive primes only.
* At indices $7,9,14,18$ in $E_7$, each torus has the corresponding factor $\Phi_i$ times $q-1,q-1,q+1,q+1$, respectively, all divided by $(2,q-1)$. Any nonprimitive prime in the $\Phi_i$ factor is odd and divides the matching $q\pm1$. Hence the barriers in the computation are valid even when the order contains additional powers of 3 or 7.

For the congruence arguments with degree $d=2,4,6$, let $(Q,z_0,C,K,L)$ respectively be
\[
(1024,3,4,13,42),\qquad(1024,1,128,65,66),\qquad(2048,3,128,200,603).
\]
The text gives $N_\ell\le C\ell^{dV}$ in these cases. Since $R\ge(q-1)^d/z_0$, $1+kR=\ell^a\le N_\ell/\ell$ implies
\[
k<\frac{z_0 C}{2}\left(\frac{Q+1}{Q-1}\right)^d<K+1,
\qquad
\ell^{\min(a,V)}\ge(R/C)^{1/d}>L.
\]
For the modulus estimate use both $\ell^a>R$ and $\ell^{dV}\ge N_\ell/C>R/C$. The strict endpoint comparisons, the bounds (8) against the nonneighbor products, the factorial cutoffs, and the different-characteristic comparison at the thirteen endpoints are checked in [the independent verifier](../independent_audit.py), function `low_endpoints`. The ratio in the last comparison increases, since the numerator has degree at least one more than the sum of the power exponents in the denominator and $(1+d\log_2 q)/q$ decreases here. For the factorial comparison, $m>q^k/2$ gives $m!/2>(q^k/4)^{q^k/4}/2$. The ratio to $2q^d$ increases for $q\ge Q$ since $kQ^k/4>d$ in the two stated ranges.

