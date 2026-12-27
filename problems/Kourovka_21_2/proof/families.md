# Low classical degrees and exceptional groups

This appendix to [solution.md](solution.md) gives a mathematical argument with exact finite calculations in [families.py](../replay/families.py). It treats simple $L_3(q),U_3(q),\mathrm{PSp}_4(q)$ and the exceptional families of finite simple groups. The Tits group is in the main sieve. Small derived-group isomorphisms are covered under their simple names. The argument uses CFSG and prime graph results. It has no Lean certificate.

## 1. Prime sets

Write $q=p^f$, $N=|S|$, $N_p=q^\nu$, and $\Phi_i$ for a cyclotomic polynomial. The table gives the largest exponent $D$ allowed for $\operatorname{ord}_r(q)$ at nondefining primes by the order formula. For each $i$ in the list $I$, odd primes of order $i$ for the base $q$ are nonadjacent to $p$. Only the required indices are listed. In a row with two signs use $\epsilon=1$ for the first group, $-1$ for the second. For $G_2$ use $\epsilon=1$ if $q\equiv2\bmod3$, and $-1$ otherwise.

| $S$ | $\nu$ | $D$ | $I$ | $R$ |
|---|---:|---:|---|---|
| $L_3,U_3$ | 3 | 3 or 6 | 3 or 6 respectively | $(q^2+\epsilon q+1)/\gcd(3,q-\epsilon)$ |
| $\mathrm{PSp}_4$ | 4 | 4 | 4 | $(q^2+1)/\gcd(2,q-1)$ |
| $^2B_2$ | 2 | 4 | 4 | $q^2+1$ |
| $^2G_2$ | 3 | 6 | 6 | $q^2-q+1$ |
| $G_2$ | 6 | 6 | 3, 6 | $q^2+\epsilon q+1$ |
| $^3D_4$ | 12 | 12 | 12 | $\Phi_{12}(q)$ |
| $^2F_4$ | 12 | 12 | 12 | $\Phi_{12}(q)$ |
| $F_4$ | 24 | 12 | 8, 12 | $\Phi_{12}(q)$ |
| $E_6,{}^2E_6$ | 36 | 12 or 18 | 8, 9, 12 or 8, 12, 18 | $(q^6+\epsilon q^3+1)/\gcd(3,q-\epsilon)$ |
| $E_7$ | 63 | 18 | 7, 9, 14, 18 | separate argument |
| $E_8$ | 120 | 30 | 15, 20, 24, 30 | $\Phi_{15}(q)\Phi_{24}(q)\Phi_{30}(q)$ |

Each displayed $R$ is odd, coprime to $N/R$, and there is no edge between a prime of $R$ and a prime of $N/R$. Some rows combine several components. The inputs are the torus orders and adjacency criteria in [Vasil'ev and Vdovin, §§1–4](https://arxiv.org/pdf/math/0506294) and the [later torus calculations](https://old.math.nsc.ru/~vdovin/Papers/2012/vasvdov.pdf#page=11). For instance the choice for $G_2$ avoids the factor 3 shared with $q^2-1$. For $E_8$ the three indicated cyclotomic values have no nonprimitive prime factors by the valuation rule of [large_rank.md](large_rank.md) §2. See [the separation checks](lemmas.md#4-separation-and-the-low-family-inequalities) for the precise torus types, including the corrected lists for $E_7,E_8,{}^2F_4$.

In $E_7$ use four blocks of odd primes of multiplicative order $7,9,14,18$ for $q$. The relevant torus orders are respectively
\[
 (q^7-1)/d,\quad(q-1)\Phi_9(q)/d,\quad
 (q^7+1)/d,\quad(q+1)\Phi_{18}(q)/d,\qquad d=\gcd(2,q-1).
\]
A block prime can be adjacent outside its own block only to primes of $(q-1)/d$ for the first two blocks, or $(q+1)/d$ for the last two. The characteristic is excluded by the unipotent adjacency criterion. Each prime of $N$ therefore has at least two entire blocks of nonneighbors. In particular for odd $q$ one of $(q-1)/2,(q+1)/2$ is odd. For a prime in a block, all three other blocks are unavailable.

## 2. Reducing to an almost simple group

Let $M$ be minimal normal in $G$. If it is abelian it has order $\ell^a$ for $1\le a<v_\ell(N)$ by the normal Sylow obstruction. For every prime $r$ nonadjacent to $\ell$ in $S$ the whole Sylow $r$-subgroup acts freely on $M\setminus\{1\}$. Consequently
\[
 \prod_{r\text{ nonadjacent to }\ell}N_r\mid\ell^a-1. \tag{6}
\]
Nonneighbors here are distinct from the vertex itself.

After (6) is excluded for every prime, $M=T^k$ with $T$ nonabelian simple, hence of even order by the classification. In a row having $R$, at least one prime of $R$ occurs in $T$. Indeed, suppose $\gcd(R,|T|)=1$. Choose any prime $r\mid R$ and any element $x\in G$ of order $r$. A nonidentity element fixed by $x$ in $M$ would have a power of prime order dividing $N/R$, giving a forbidden mixed order. Thus conjugation by $x$ is fixed-point-free on $M$ off the identity and has exact order $r$. [Thompson's theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC222601/) would make $M$ nilpotent, impossible. Now take a prime $r\mid\gcd(R,|T|)$. If $k>1$ an involution in another factor commutes with an element of order $r$, giving the forbidden order $2r$. Hence $k=1$.

In $E_7$ the four blocks in §1 are nonempty by Zsigmondy and pairwise nonadjacent across blocks. The graph of $G$ therefore has a coclique of size four and one of size at least three containing 2. By [Vasil'ev, Lemma 2.1](https://arxiv.org/pdf/1405.4374#page=10) the quotient by the solvable radical is almost simple. That radical is trivial, since a nontrivial solvable normal subgroup would contain an abelian minimal normal subgroup of $G$. This gives (7) directly for this row.

In the rows with $R$ a nontrivial centralizer of $T$ in $G$ would contain another minimal normal subgroup and hence an involution commuting with an element of order $r$ from $T$, impossible. Thus in all cases we are left with
\[
 T\le G\le\operatorname{Aut}(T),\qquad N=j|T|,\qquad j\mid |\operatorname{Out}(T)|. \tag{7}
\]

## 3. Excluding abelian minimal normal subgroups

Use direct checks for $q<2048$ in the two $E_6$ families, $q<64$ in $E_7,E_8$, and $q<1024$ in the other rows. The code skips targets already handled by the main sieve and identifies $\mathrm{PSp}_4(3)$ with $U_4(2)$. It factors the order via cyclotomic values and checks the product and primality of the factors. It tests all possible exponents in (6) using the displayed separation and, when needed, additional nonneighbors of $p$. For $E_7$ it uses the four torus blocks directly. For these fields it also enumerates every simple divisor order and tests (7). All 1,883 additional cases pass both exclusions. See [families.json](../replay/families.json).

For the rest of this appendix $q$ is at least the cutoff in its row. For $\ell=p$, each $i\in I$ gives a prime of order $fi$ for the base $p$ by Zsigmondy. This prime has order $i$ for the base $q$, so (6) forces $f\operatorname{lcm}(I)\mid a$. This is at least $f\nu$ in every row. For $\ell\mid R$ the inequality $N/R>R$ excludes (6) directly. For the characteristic argument $fi\ge3$. At $p=2$ the field cutoffs force $fi>6$.

Consider $\ell\ne p$ outside $R$ in the rows with $R$. We need $\ell^a=1+kR$ with $k\ge1$, and also $\ell^a\le N_\ell/\ell$. In Suzuki, $N/R=q^2(q-1)$ suffices to exclude this. In the small Ree groups $N/R=q^3(q^2-1)$, with nondefining prime powers at most $2(q+1)<R$.

**Degree three, symplectic rank two, and $G_2$.** For $\ell\mid q^2-1$ set $V=\max(v_\ell(q-1),v_\ell(q+1))$. In the first three cases the nondefining part of $N/R$ divides $(q^2-1)^2$. In $G_2$ the nondefining part of $N$ is $(q^2-1)^2\Phi_3(q)\Phi_6(q)$. A prime outside $R$ not dividing $q^2-1$ has $N_\ell\le q^2+q+1$ there, too small after division by $\ell$. For the remaining primes $N_\ell\le4\ell^{2V}$, since the extra contribution at 3 from the cyclotomic pair is at most 3 and at 2 one of $q\pm1$ has valuation one. Thus $k\le13$ and $\ell^{\min(a,V)}\ge\sqrt R/2$. Pick $\sigma=\pm1$ with $\ell^V\mid q-\sigma$. Write $R=F(q)/d$ with $F(X)=X^2+\epsilon X+1$ or $X^2+1$, $d\le3$. Reducing $d\ell^a=d+kF(q)$ modulo $\ell^{\min(a,V)}$ forces this large modulus to divide $d+kF(\sigma)$, an integer between 1 and 42. This is impossible for $q\ge1024$.

**Triality and the large Ree groups.** For $^3D_4$ the nondefining part after removing $R$ is $(q^2-1)^2(\Phi_3(q)\Phi_6(q))^2$. Prime powers are at most $(q^2+q+1)^2$ or $9(q+1)^2$. For $^2F_4$ the corresponding product is $(q^2+1)(q^4-1)(q^3+1)(q-1)$, with prime powers at most $(q^2+1)^2$, $3(q+1)^2$ or $q^2-q+1$. Here $q$ is even and the only overlap of $\Phi_6(q)$ with $q+1$ contributes at most 3. In both types $N_\ell/\ell<R$.

**$F_4$.** The indices in $q^i-1$ are $2,6,8,12$. For $\ell\nmid q^2-1$ outside $R$ the multiplicative order is 3, 4, 6 or 8. Hence $N_\ell\le\max((q^2+q+1)^2,q^4+1)$, too small after division by $\ell$. For $\ell\mid q^2-1$, lifting the exponent gives $N_\ell\le128\ell^{4V}$. The 2-adic exponents beyond $4V$ sum to at most $1+1+3+2=7$, and the extra odd prime power is at most 9. Thus $k\le65$ and $\ell^{\min(a,V)}\ge(R/128)^{1/4}>66$. But $\Phi_{12}(\pm1)=1$, so this modulus divides $1+k$.

**$E_6,{}^2E_6$.** Put $z=\epsilon q$. The indices in $|z^i-1|$ are $2,5,6,8,9,12$. For $\ell\nmid q^2-1$ outside $R$ the possible orders of $z$ are $3,4,5,6,8,12$. For order 3 there are three factors and $\ell\ge7$, giving $N_\ell/\ell\le(q^2+q+1)^3/7<R$. For orders $4,5,6,8,12$ the cyclotomic multiplicities are $2,1,2,1,1$ and $N_\ell\le(q+1)^4$. There is no further lifting factor, since the quotients of the indices by the corresponding orders have no such prime divisor. For $\ell\mid q^2-1$ we have $N_\ell\le128\ell^{6V}$. At 2 the four even indices contribute at most seven extra powers, and at odd primes the largest extra factor is $3^4$. Thus $k\le200$ and $\ell^{\min(a,V)}\ge(R/128)^{1/6}>603$. Reduction of $d\ell^a=d+k(q^6+\epsilon q^3+1)$ modulo this power gives a positive multiple at most $3+3k\le603$, impossible.

**$E_7,E_8$.** Every nondefining prime power is at most, respectively,
\[
 2^{10}(q+1)^7,\qquad 2^{32}(q+1)^8. \tag{8}
\]
For an odd prime of order $t$ use $\Phi_t(q)\le(q+1)^{\varphi(t)}$ and lifting the exponent on multiples of $t$. The number of such indices times $\varphi(t)$ is at most 7 or 8 respectively, by the lists $(2,6,8,10,12,14,18)$ and $(2,8,12,14,18,20,24,30)$. The additional prime power is bounded by the prime part of the product of the indices. At 2 each even index $i$ contributes at most $(q+1)2^{v_2(i)}$. In $E_7$ two nonneighbor blocks together contribute at least $(q-1)^{12}/(18\cdot14)$ by the cyclotomic valuation rule. In $E_8$ we have $R\ge(q-1)^{24}$. These exceed the respective bounds (8) for $q\ge64$. Explicit endpoint checks for these estimates and the three preceding modulus contradictions appear in [the supplement](lemmas.md#4-separation-and-the-low-family-inequalities).

## 4. Identifying the almost simple group

For a sporadic group or the Tits group of order $m$ only $p\mid 2m$ and $f\nu\le v_p(2m)$ need be tried with $N=m$ or $2m$. The verifier performs the 41 comparisons left by the cutoffs.

For $T=A_m$ the order lower bounds already give $m\ge9$, and $j\le2$. Every odd prime $r$ nonadjacent to 2 must satisfy $m-4<r\le m$ by disjoint cycles. It has multiplicity one. Thus the full product at the odd nonneighbors of 2 is at most $m^2$. It is at least $R$ in the corresponding rows, and at least $(q-1)^{12}/252$ in $E_7$. For the targets through $G_2$ in the table this gives $m>q/2$ while $N<2q^{14}$. For the other rows $m>q^2/2$ while $N<2q^{248}$. In both ranges the largest half of the factors of $m!$ alone give $m!/2>N$.

If $T$ is of Lie type in characteristic $\ell\ne p$, the standard order formulas give $|T|\le |T|_\ell^3$ and $|\operatorname{Out}(T)|\le4\log_2 |T|$. For classical groups the first estimate is detailed in [large_rank.md](large_rank.md) §3. For exceptional types the order polynomial degrees are strictly below three times the characteristic exponent and the factors with positive sign give a correction smaller than 2. The outer bound follows from the diagonal, graph and field factors, including the factor 6 for triality in $D_4^+$. Consequently $N\le4\log_2(N)\,N_\ell^3$.

The following bounds contradict this. Here $q^d/4<N<2q^d$, and for Suzuki and small Ree one can use $q^d/2<N<2q^d$. The bounds follow from the preceding prime-power calculations and the formula for $R$.

| Types | $d$ | upper bound for $N_\ell$ |
|---|---|---|
| $L_3,U_3,\mathrm{PSp}_4,G_2$ | $8,8,10,14$ | $4(q+1)^2$ |
| $^2B_2$ | 5 | $2q$ |
| $^2G_2$ | 7 | $q^2+1$ |
| $^3D_4,{}^2F_4,F_4$ | $28,26,52$ | $128(q+1)^4$ |
| $E_6,{}^2E_6$ | 78 | $128(q+1)^6$ |
| $E_7,E_8$ | $133,248$ | (8) |

For Suzuki use the two coprime factors $q\pm\sqrt{2q}+1$ of $q^2+1$. For $E_7,E_8$ the lower estimate follows by retaining at least $(1-1/q)^8$ of the leading term before division by the center. For the other groups one may bound each nondefining factor of degree $a$ between $(q-1)^a$ and $(q+1)^a$ using its cyclotomic roots. For a direct check substitute $4(1+d\log_2 q)$ for $4\log_2 N$ on the right and the lower bound for $N$ on the left. The ratio of left to right increases beyond each cutoff.

### Same characteristic

Let the parameter for $T$ be $u=p^b$ and attach $D',\nu'$ by the same convention, using the classical table in [large_rank.md](large_rank.md) §4 and the exceptional table above. We claim $bD'=fD$. If the left side were larger, Zsigmondy gives a primitive prime of $p^{bD'}-1$ dividing $|T|$ but absent from $S$. If the right side is larger, a primitive prime $r$ of $p^{fD}-1$ is present in $S$, missing from $T$ and must divide $j$. But $r>fD>bD'$ precludes field and graph factors, and $fD>2b$ precludes the diagonal factors. The exponent used here is at least 3 and exceeds 6 whenever $p=2$, so the primitive divisor exists by [the exponent check](lemmas.md#2-primitive-primes-and-changes-of-field). Primitive primes at the top exponent divide the corresponding simple orders by their order formulas. For linear degree 2 the odd primitive prime is not removed by division by $\gcd(2,u-1)$.

It follows that $\nu'/D'\le \nu/D\le4$. This limits linear degree to 9, unitary degree to 17, symplectic or odd orthogonal rank to 8, positive even orthogonal rank to 8 and negative even orthogonal rank to 9. $B_m,C_m$ share an order and an outer upper multiple. Include every exceptional type. These are the rows in `rows()` of the verifier.

Put $f=ah$, $b=ch$ with $\gcd(a,c)=1$. Then $a=D'/\gcd(D,D')$, $c=D/\gcd(D,D')$, and $x=p^h$. Express the two orders as
\[
 N=x^{a\nu}A(x)/z_S,\qquad |T|=x^{c\nu'}B(x)/z_T,
\]
where $z_S,z_T$ are the central divisors, $z_S\le3$, $z_T\le17$. The integer polynomials $A,B$ have constant terms $\pm1$. The possible $j$ divide the upper multiple `upper` in the code, in particular $j\le34ch$ with $c\le30$.

If $a\nu>c\nu'$, then $x^{a\nu-c\nu'}\mid j$, so $x\le34ch$. If the characteristic exponents are equal, reduce $z_TA(x)=jz_SB(x)$ modulo $x$. Unless the two signed constants agree exactly, $x\le17+3\cdot34ch$. In the remaining case $z_T=jz_S$ and $A(x)=B(x)$. The code compares the full coefficient lists. For distinct rows of equal characteristic exponent the polynomials differ, and when the constants agree the first nonzero coefficient of $A-B$ has absolute value 1. After removing the initial power of $x$, reduction modulo $x$ rules out equality. Equal rows give $N=|T|$.

Therefore every possible smaller order has $x\le17+3\cdot34\cdot30\log_2 x$, forcing $x\le65536$ by monotonicity above that value. The code enumerates prime powers through this bound with the indicated filters, retaining only admissible fields and exact parameter ratios. In the 234 distinct type pairs it makes 1,026 integer comparisons after pruning. None gives a proper index dividing the outer multiple. This completes the reduction (7).
