# Further checks on the affirmative proof

This supplement uses the notation and numbered formulas of [the proof](solution.md).

## Simple names and outer factors

Use [ATLAS, Chapter 3 §§3–5 and Table 5](https://gaetan.chenevier.perso.math.cnrs.fr/ALG1/ATLAS.pdf), [Byott §5, proofs of Lemmas 5.3–5.5 and Tables 1–4](https://nyjm.albany.edu/j/2015/21-40v.pdf#page=10), [Vasil'ev–Vdovin, Table 1 and §1](https://arxiv.org/pdf/math/0506294#page=3), and the [GAP Character Table Library](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/). In version 1.3.11 the alternative names in data/ctprimar.tbl identify $L_2(7)=L_3(2)$, $L_4(2)=A_8$, and $\mathrm{PSp}_4(3)=U_4(2)$. Byott also records $L_2(4)=L_2(5)=A_5$ and $L_2(9)=A_6$. Here equality of names denotes isomorphism. Keep separate spectra for $A_8,L_3(4)$ and for $B_n(q),C_n(q)$ at odd $q$. At even $q$ the latter pair are isomorphic. The smaller orthogonal ranks are accounted for by $B_2=C_2$, $D_3=A_3$ and twisted $D_3$, with the $D_2$ types yielding a product or a rank-one group.

Omit the nonsimple $L_2(2),L_2(3),U_3(2),{}^2B_2(2)$ and the full groups $\mathrm{PSp}_4(2),G_2(2),{}^2G_2(3),{}^2F_4(2)$. The last four have simple derived groups $A_6,U_3(3),L_2(8),{}^2F_4(2)'$, respectively. For the last of these the divisor 2 in Byott is the derived-subgroup index. Its [order is 17,971,200](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/2F4%282%29%27.html) and its outer group has order two. Byott's reference to twisted triality in the prose on p. 893 is to $^3D_4$, as in Tables 3–4. Use the rank exclusion $(2,2)$ of Table 1 for the symplectic family. The sporadic outer orders divide two. The [prime factorizations and outer orders](../atlas_orders.json) are from ATLAS Table 1 and its separate Tits entry. For $A_m$ they equal two except for $m=6$, where the order is four.

The outer group is soluble by [Schreier's theorem](https://arxiv.org/pdf/1102.3037#page=2). In applying the Frattini argument to $P\in\mathrm{Syl}_p(K)$ with $K\lhd G$, every $G$-conjugate of $P$ is already a $K$-conjugate. This gives $G=K N_G(P)$. In the automorphism estimate, maximal subgroups of a finite $p$-group are normal of index $p$ by the normalizer condition. Their intersection $\Phi(P)$ contains commutators and $p$th powers. If lifts of a basis generated a proper subgroup, a maximal subgroup containing it would map onto $P/\Phi(P)$, which is impossible. Thus the basis argument works for arbitrary Sylow subgroups. In the centralizer alternative of (4) the power used to obtain order $d$ need not retain its original image.

## A smaller sporadic check

The pairs come from the two cocliques in [revised Table 2](https://arxiv.org/pdf/math/0506294#page=26) or, for Tits, [Table 9](https://arxiv.org/pdf/math/0506294#page=32). Parentheses in this table denote a pair of primes.

| Groups | Forbidden pair or pairs for each |
|---|---|
| $M_{11},M_{12}$ | $(3,11)$ |
| $M_{22},M_{23},M_{24}$ | respectively $(7,11),(7,23),(2,23)$ |
| $J_1,J_2,J_3,J_4$ | respectively $(7,19),(5,7),(17,19),(37,43)$ |
| $HS,McL$ | $(5,11)$ |
| $Suz$ | $(2,11)$ and $(5,7)$ |
| $Co_1,Co_2,Co_3$ | respectively $(13,23),(5,23),(5,23)$ |
| $He,Ru,O'N,HN$ | respectively $(7,17),(13,29),(19,31),(2,19)$ |
| $Ly,Th$ | respectively $(37,67),(19,31)$ |
| $Fi_{22}$ | $(2,13)$ and $(5,7)$ |
| $Fi_{23},Fi_{24}'$ | respectively $(17,23),(23,29)$ |
| Baby Monster, Monster, Tits | respectively $(31,47),(59,71),(3,5)$ |

Allow every unlisted edge. For each target use (3) to select a connected component, enumerate simple divisors containing it, and try every allowed outer index. For every proper order that gets this far there is a prime $r$ of the kernel and a prime $s$ of the socle giving a listed nonedge and $|T|\nmid|\mathrm{GL}_{v_r(|K|)}(r)|$. This contradicts (4). The function sparse_sporadics in [the independent check](../independent_audit.py) uses only the displayed pairs and simple/outer orders to make these decisions. It also compares the pairs with the library as a separate check. The records under sparse_certificates in [the output](../independent_results.json) give the forced set and each tuple $(T,j,r,a,s)$.

## Coarser independence bounds

Here is an alternative for the only uses of a large independence number. For a classical simple group of parameter $u$ and natural degree or rank $m$, count its characteristic and 2 separately. In $L_m,U_m$ group the other primes by the order of $u,-u$ respectively. For each fixed length at least two, all such primes lie in a torus with a part of that length. They survive the central denominator. For length one use the all-ones partition when $m\ge3$. Its order is $(u\mp1)^{m-1}/(m,u\mp1)$, retaining every odd prime of $u\mp1$. Degree two follows from the three-block argument. Thus $t\le m+2$.

For $B,C,D$ give an odd nondefining prime of odd order $i$ for $u$ a positive part of length $i$, and one of even order $2i$ a negative part of length $i$. All primes with the same signed length form a clique. When $i=m$ a signed full part can only occur if the sign is allowed, by the order formula. Primes of lengths at most $\lfloor(m-1)/2\rfloor$ together form one clique since any two such parts fit with at least one place left to fix sign parity. There are at most two signed choices at every larger length. This gives $t\le m+5$ including the characteristic and 2. These uses of tori follow from [Lemma 1.2](https://arxiv.org/pdf/math/0506294#page=3).

The exceptional groups other than the Suzuki and Ree families have at most 30 multiplicative orders and hence at most 32 vertices in a coclique by the same-index observation following [Lemma 1.4](https://arxiv.org/pdf/math/0506294#page=6). For Suzuki and Ree count the at most six torus factors of Lemma 1.5 and the exceptional primes $2,3,p$ separately. For sporadics and Tits count distinct prime divisors, at most 15. These estimates suffice for large rank. In the alternating proof let $n\ge1000$. The interval contains more than $\sqrt{2n}+3$ primes by the same estimate, since $\log(500)<25/4$ and the ratio $\sqrt n/\log(n/2)$ increases. The characteristic valuation gives $m<\sqrt{2n}+1$ in the linear and unitary types, and $m<\sqrt n+1$ in the others since $\nu'\ge m(m-1)$. Both clique bounds are then strictly too small.

## The factorial at signed order one

For the signed parameter $z=\pm u$ and an odd prime $r\mid z-1$, the valuations of $z^i-1$ at $i=2,\ldots,m$ sum to
\[
(m-1)v_r(z-1)+v_r(m!).
\]
For instance $u=4,m=3,r=3,z=4$ gives valuations 1 and 2. The extra factor 3 does not divide $2!$. This is why the corrected estimate uses $m!$. The elementary bound $(m!)_r\le 2^{m-1}$ in [the supporting lemmas](lemmas.md) gives the required coefficient without any change of cutoff. For signed order $t>1$ the indices are $t,2t,\ldots,\lfloor m/t\rfloor t$, so the smaller factorial is valid there.
