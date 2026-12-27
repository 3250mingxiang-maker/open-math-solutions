# Symplectic and orthogonal targets left after the two-prime argument

This is the last part of the proposed mathematical proof in [solution.md](solution.md). The finite inequalities and type comparisons are in [last_rows.py](../replay/last_rows.py) and [last_rows.json](../replay/last_rows.json). This part is not formalized.

## 1. A simple section with many specified prime powers

By [large_rank.md](large_rank.md) and [two_levels.md](two_levels.md) we need only consider $N=|S|>10^{60}$ with the following parameters. Write $q=p^f$ and $N_p=q^\nu$.

| Types | Range | $l$ | $\nu$ | $h$ |
|---|---|---:|---:|---:|
| $B_n,C_n$ | $3\le n\le159$ | $n$ | $n^2$ | $n$ for odd $n$, $2n$ for even $n$ |
| $D_n^+$ | $4\le n\le158$, $n$ even | $n-1$ | $n(n-1)$ | $2(n-1)$ |

Put $D=2l$. Then $h$ is the smallest **positive** integer congruent to $\nu$ modulo $D$. Form the set of indices
\[
 \mathcal B=\{2i:n/2<i\le l\}\ \cup\
 \{i:n/2<i\le l,\ i\text{ odd}\},
\]
adjoining $n$ in type $D_n^+$. Let $R_e$ be the odd primes with $\operatorname{ord}_r(q)=e$. All these indices exceed 2. Each block contains a prime of order $fe$ for the base $p$ by Zsigmondy. The possible exception $p=2,fe=6$ has $N\le10^{60}$ in the applicable rows, checked explicitly. Write
\[
 k_e(q)=\Phi_e(q)/\gcd(e,\Phi_e(q)),\qquad
 P_e=\prod_{r\in R_e}N_r=k_e(q)^{m_e},
\]
where $m_e=2$ for the added index $n$ of $D_n^+$ and 1 otherwise. The expression for the primitive part follows from the cyclotomic valuation rule in [large_rank.md](large_rank.md) §2. The multiplicities follow from the order factors. A high index $2i$ occurs only at $q^{2i}-1$ and an odd high index $i$ occurs there too, for a different set of primes. The extra index $n$ occurs both at $q^{2(n/2)}-1$ and in the last factor $q^n-1$.

Every transversal of these blocks is a coclique. In a signed partition the high indices require respectively a negative part of length $i$ or a positive part of length $i$. The extra index $n$ needs length at least $n/2$ and cannot share a part with a different high index. In particular a positive part of length $n$ cannot support one of the other indices, since none divides $n$. The top blocks, with indices
\[
 \mathcal H=\{2l\}\cup\{l\text{ if }l\text{ is odd}\},
\]
are nonadjacent to $p$. At least one of these blocks is nonadjacent to 2. For odd $q$ this follows also by checking the parity of the torus orders. In $B,C$ a full part has order $(q^n\pm1)/2$, and for even $n$ the plus sign gives odd order. For odd $n$ use whichever of the two is odd. In $D^+$ the torus orders at the two indices are $(q^l\pm1)(q\pm1)/4$ with matching signs. One is odd. These assertions use [Vasil'ev and Vdovin, §§1–4](https://arxiv.org/pdf/math/0506294).

Since $|\mathcal B|\ge3$, we have $t(G)\ge3$ and $t(2,G)\ge2$ by prime graph inclusion. Use the finite-group theorem stated in [Vasil'ev, Lemma 2.1](https://arxiv.org/pdf/1405.4374#page=10), also [Ahanjideh and Iranmanesh, Lemma 2.7](https://www.pmf.ni.ac.rs/filomat-content/2014/28-9/F28-9-11.pdf#page=3). For the solvable radical $K$ it gives
\[
 T\le X=G/K\le\operatorname{Aut}(T)
\]
with $T$ nonabelian simple. At most one prime of each coclique of size at least three divides $N/|T|$. We use only these conclusions, including in the exceptional alternative concerning a prime of $K$ nonadjacent to 2. Choosing a transversal through two offending primes in different blocks shows that $P_e\mid |T|$ for all but at most one block $e$.

## 2. How the bijection forces the characteristic to remain in the quotient

For each omitted index $b$ let $P(b)=\prod_{e\in\mathcal B,\ e\ne b}P_e$. We have $P(b)\mid |X|$ for at least one $b$. The bounds in §5 give $P(b)>q^n$ for every $b$ except possibly when $n=4$ and just the blocks 3 and 6 remain. In that case
\[
 P(b)=k_3(q)k_6(q)=\frac{q^4+q^2+1}{\gcd(3,q^2-1)}>\frac{q^4}{3}.
\]
This product is odd, while $|X|$ is even.

Suppose $p\nmid |X|$. Then $p$ is odd. All $p$-elements of $G$ lie in $K$. By [Steinberg's count of unipotent elements, Theorem 15.2 as stated here](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-proportion-of-derangements-in-affine-classical-groups/CD897174B4C5EA11A619AA598954EAD2), $S$ has exactly $q^{2\nu}$ $p$-elements including the identity. Use the connected simply connected algebraic group of the specified type, with its defining Frobenius endomorphism and finite fixed points, as in [Vasil'ev–Vdovin §1](https://arxiv.org/pdf/math/0506294#page=2). In orthogonal type these are spin groups. Applying the theorem to the disconnected full orthogonal group would be unjustified. The central quotient has kernel prime to $p$ and each $p$-element has a unique $p$-element lift, by the commuting primary decomposition. The preimages under the given **set bijection** of all these elements are $p$-elements of $G$. Hence
\[
 |X|\le N/q^{2\nu}< q^n/2,
\]
where the last inequality uses the order formulas at odd $q$. This contradicts the block product, even in rank four since $2P(b)>q^4/2$ there. Thus $p\mid |X|$.

In all the indicated classical groups the order of a $p$-element is at most $p(2n+1)$. Indeed in a natural matrix realization, a unipotent matrix of size at most $2n+1$ is killed by the first power of $p$ at least that size, by the binomial formula. Central quotients preserve this upper bound. It applies to every section of $G$ by spectrum inclusion.

We use the following elementary observation. A $p$-group acting freely on the nonzero vectors of a nonzero vector space in a different characteristic has no subgroup $C_p\times C_p$. Otherwise over the algebraic closure there is a common eigenvector for this abelian subgroup, whose character has nontrivial kernel. The existence of a fixed vector for a given element descends by the rank of its matrix minus the identity. A finite $p$-group with no such subgroup is cyclic or generalized quaternion, by the classical unique-subgroup-of-order-$p$ theorem (a central subgroup of order $p$ would commute with every other one). Its order is at most twice its exponent. The same observation applies to a free action on the nonidentity elements of an $r$-group by restricting to the elements of order dividing $r$ in its center. For the group classification here see [Conrad, Theorem 4.10](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf#page=8). A generalized quaternion group has a cyclic subgroup of index two.

Choose $s$ of order $fD$ for the base $p$ in the top block $R_D$. We show $s\nmid |K|$. Otherwise take the first chief factor $A/B$ of $G$ containing $s$, in a chief series passing through $K$. Then $A\le K$, so $A/B$ is an elementary abelian $s$-group. Put $p^a=|B|_p$. The normalizer of a Sylow $p$-subgroup of $B$ maps onto $G/B$ and contains an element of order $s$. Its action is free off the identity because $ps$ is forbidden. Thus $fD\mid a$, also true if $a=0$. On the other hand a Sylow $p$-subgroup of $G/B$ acts freely on $(A/B)\setminus\{1\}$ for the same reason. Its order $p^{f\nu-a}$ is at most $2p(2n+1)$. The exponent $f\nu-a$ is positive because $p\mid |X|$, and it is congruent to $f\nu$ modulo $fD$. Thus this order is at least $q^h$, contradicting $q^l>2q(2n+1)$ verified in §5.

Now put $p^a=|K|_p$. Since $s\mid |X|$, the normalizer of a Sylow $p$-subgroup of $K$ likewise gives $fD\mid a$. We conclude that
\[
 |X|_p\ge q^h,\qquad v_p(|X|)\equiv f\nu\bmod fD. \tag{11}
\]
If **any** prime $r$ nonadjacent to $p$ divided $|K|$, the normalizer of a Sylow $r$-subgroup of $K$ would map onto $X$. A Sylow $p$-subgroup of the normalizer acts freely off the identity of that $r$-group. Its order is at least $|X|_p$ and at most $2p(2n+1)$, impossible. In particular $P_e\mid |X|$ for every top block. Therefore we can take the single omitted block $b$ for $X$ outside $\mathcal H$ throughout the rest of the argument.

## 3. Eliminating other kinds of simple socle

**Sporadic or Tits.** If $|T|=t$, then $q^h\mid 2t$ and $t\mid N$. For each $p\mid 2t$ it suffices to check $fh\le v_p(2t)$. The code checks these possibilities, including the requirement that $2t$ must contain all block products except possibly one nontop block. None survives.

**Alternating.** Suppose $T=A_m$. We have $q^h>1440$ by §5, so $m\ge7$, $X$ embeds in the symmetric group and $m>(p-1)fh$ by $v_p(m!)<m/(p-1)$. For a prime $\ell\ne p$ we have $N_\ell\le[4(q+1)]^n$ by the lifting calculation of [two_levels.md](two_levels.md) §3. For odd $p$, using $\ell=2$ gives
\[
 m\le2n(3+f\log_2 p)+4
\]
from $2^{\lfloor m/2\rfloor-1}\mid |A_m|$. As $h\ge n\ge3$ this forces $p<20$ by comparison with $(p-1)fh$. For $p=2$ use $\ell=3$ and $\lfloor m/3\rfloor\le v_3(m!)$. In all cases $m\le 3n(4+f\lceil\log_2 p\rceil)$. Indeed at $p\ge20$, $p-1>2(3+\log_2p)+4/3$ by evaluating at 20 and differentiating. Division by $nf$ then gives a contradiction.

Put $w=\max(4,p)$. Every prime $r$ in the block $R_D$ occurs in $X$ and hence in $A_m$. Nonadjacency with $p$ gives $r>m-w$ by disjoint cycles (use two transpositions at 2). We have $m\ge2w$ by the lower bounds just given, using $q^h>1440$ for the smallest primes. Thus $k_D(q)$ divides the product of the last $w$ integers through $m$ since it divides $|X|$ and each of its primes exceeds $m/2$. By the primitive-part estimate in [large_rank.md](large_rank.md),
\[
 p^{f\varphi(D)}\le4D\,[3n(4+f\lceil\log_2p\rceil)]^w .
\]
For each $p,n$ the verifier stops when the inequality reverses and the left side grows faster from that step onward, using the ratio of consecutive values on the right, which decreases. For the remaining fields test $m!/2\mid N$ starting at the lower bound and stopping at the first failed divisibility. No $m$ also passes the last-$w$ condition.

**Lie type in characteristic $\ell\ne p$.** Put $M=|T|_\ell$. If $T=L_2(u)$, the independence number is at most three by the rank-one blocks, so $|\mathcal B|\le4$. A Sylow $p$-subgroup of $T$ for $p\ne\ell$ is cyclic or dihedral, including the four-group, with order at most twice the maximum element order at $p$. Hence
\[
 |X|_p\le 8p(2n+1)\log_2 N
\]
by $|\operatorname{Out}(T)|\le4\log_2 N$. Section 5 excludes this. For odd $p\ne\ell$ the full $p$-part lies in one cyclic torus. For $p=2$ and $u$ odd, the cyclic torus corresponding to the sign with $4\mid u\pm1$ already has half the full 2-part. The bound thus needs only the torus orders, independently of the dihedral description.

For all other Lie types,
\[
 |T|\le M^{8/3},\qquad |\operatorname{Out}(T)|\le 4\log_2 M .
\]
These follow from the order and automorphism formulas. The largest ratio of order degree to characteristic exponent is $8/3$ in linear and unitary degree three, where the product correction is less than one. For Suzuki the ratio is $5/2$ with correction below one. For the other exceptional types the spare degree more than covers the correction, which is smaller than 2. The outer bound allows all diagonal, graph and field factors, including triality. See [the order estimates](lemmas.md#3-details-on-the-order-estimates).

If $\ell$ lies in a retained block, then $M\le(q+1)^{w_*}$ for $w_*=\max_{e\ne b}m_e\varphi(e)$ by the cyclotomic bound. In this case
\[
 q^hP(b)\le |X|\le 4(\log_2 M) M^{8/3}.
\]
If $\ell$ lies outside the retained blocks, the lower bound is prime to $\ell$ and divides $|X|$, giving the stronger
\[
 q^hP(b)\le |X|_{\ell'}\le 4(\log_2 M) M^{5/3}.
\]
Now use $M\le\alpha(q+1)^n$, where $\alpha=2^{n+v_2(n!)-1}$ in $B,C$ and $2^{n+v_2(n!)}$ in $D^+$. Indeed enlarge the nondefining product to $\prod_{i=1}^n(q^{2i}-1)$, retaining the central divisor 2 in $B,C$ at odd $q$. At 2 use $v_2(q^{2i}-1)\le\log_2(q+1)+1+v_2(i)$, and at odd primes the extra lifting factor is at most $2^{n-1}$. Thus at even $q$ one may always take $\alpha=2^{n-1}$. Both displayed inequalities fail by §5.

## 4. Same characteristic comparison and final list

Let $T$ have parameter $p^b$, with $b$ now denoting a field exponent. The top prime $s$ is in $X$ by §2. Exactly as in [two_levels.md](two_levels.md) §4, the maximal-exponent comparison gives $bD'=fD$, since a primitive prime above that ceiling could not divide $N$, and a prime of order $fD$ for $p$ cannot be supplied solely by a smaller field or graph or diagonal factor. Write $j=[X:T]$, $d=fD$. Then by (11)
\[
 g=f\nu-b\nu'\ge0,\qquad g\equiv v_p(j)\pmod d,\qquad p^{v_p(j)}\le6b.
\]
Since $\nu/D$ and $\nu'/D'$ are multiples of $1/4$, a nonzero remainder of $g$ modulo $d$ is at least $d/4$. Again $p^d\le(3d)^4$ would give $d\le24$, $p\le12$. The code checks the four remaining field inputs above the order cutoff against every candidate and excludes a nonzero remainder. Thus $\nu/D-\nu'/D'$ is a nonnegative **integer**.

Use the same finite type list and the two primitive-prime transport tests of [two_levels.md](two_levels.md) §4. For the test going from $S$ to $T$ allow one failure among the blocks of $\mathcal B$, with no failure in a top block, by §2. As before we do not require that test for $eD'<D$, where a field factor might intervene. In the reverse test one uses every index $i\ge3$ allowed by $T$ with $iD/\gcd(D,D')>6$. This leaves the equal rows and the following distinct ones among 57,956 comparisons. Equal rows include the $B,C$ order coincidence and imply simplicity of $G$.

| $S$ | $T$ | index $e$ for a prime left in $K$ | $\lvert T\rvert_p$ |
|---|---|---:|---:|
| $B_3,C_3$ | $L_2(q^3)$ or $^2B_2(q^{3/2})$ | 4 | $q^3$ |
| $B_9,C_9$ | $E_7(q)$ | 16 | $q^{63}$ |
| $D^+_4$ | $\mathrm{PSp}_4(q^{3/2}),{}^2F_4(\sqrt q),G_2(q),{}^3D_4(\sqrt q)$ | 4 | $q^6$ |
| $D^+_4$ | $F_4(\sqrt q)$ | 4 | $q^{12}$ |
| $D_n^+$, even $n\ge4$ | $L_{n-1}(q^2)$ | $n$ | $q^{(n-1)(n-2)}$ |

Take $r$ of order $fe$ for $p$. In each of the first three rows its transported index is absent in $T$ and $r>b,3$, so the entire $r$-part of $N$ is in $K$. In the fourth row $r$ has order 8 for $\sqrt q$ and occurs in just the factor $q^4-1$ of $F_4(\sqrt q)$, whereas its part in $S$ is squared. In the last row it has order $n/2$ for $q^2$, appearing just at index $n/2$ in the linear order formula. It does not divide $q^2-1$ or the central divisor and the $r$-part in $S$ is again squared. In both rows no outer factor can absorb $r$. Thus $r^a=|K|_r>1$ in every case. In the first three rows, in the order displayed, the transported indices are $4,8$ for $B_3,C_3$, then $16$ for $B_9,C_9$, then $8,8,4,8$ for $D_4^+$. They are absent. For $F_4$ and the last row the actual shared factor is respectively $q^4-1$ and $q^n-1$, each appearing once in the socle and twice at the selected prime in the target. The prime exceeds the field exponent, is greater than 3, and cannot divide a diagonal divisor. [The independent computation](../independent_results.json) records all 86 pairs under `last_survivors`.

To check multiplicities independently, put $x=p^{\gcd(f,b)}$, $F=f/\gcd(f,b)$ and $H=b/\gcd(f,b)$. At a prime of order $fe$ for $p$, the order of $x$ is $Fe$ and that of $x^H$ is $Fe/\gcd(Fe,H)$. For the shared factors one has $8H=4F$ for $F_4$ and $(n/2)H=nF$ in the linear row. Thus they are equal integer factors, with identical valuations even at a higher prime power. At $n=4$ the transported linear index is 2 and the odd prime divides $q^2+1$, so it cannot divide $q^2-1$. The exponent-six exception at $n=6$ is below the finite cutoff.

The top prime $s$ lies in $T$ since $s>fD=bD'$ with $D'>2$ in these comparisons, or in linear degree two because it is odd and exceeds the field exponent. Its block is different from that of $r$, so $rs$ is forbidden. By (4) this forces $|T|_p\mid |\mathrm{GL}_a(r)|_p$.

For $e=4$ or 16, $r\equiv1\bmod4$ and $r\ge5$. Lifting the exponent as in (5), now on $r^i-1$ itself, gives
\[
 |\mathrm{GL}_a(r)|_p\le r^a 2^a\le (r^a)^{13/9}
\]
since $2^9<5^4$. For $e=4$ the $r$-part is at most $q^2+1$ in rank three and $(q^2+1)^2$ in rank four. Since $q>10$ in these cases, $(q^2+1)^{13}<q^{27}$, contradicting the table. For $e=16$ use $r^a\le q^8+1$, which suffices even with exponent 3. In the last row for $n\ge6$ the leftover $r$-part is at most $q^{n/2}+1$ since its order for $q$ is $n$. The general bound $(r^a)^3$ is then smaller than $q^{(n-1)(n-2)}$. Thus every distinct row fails. For clarity, $(1+1/100)^{13}<10$ gives the asserted inequality at every $q>10$. At $n\ge6$ one has $3(n/2+1)\le(n-1)(n-2)$.

## 5. Checking the numerical inequalities

The routine `power_checks` uses only integers. For $W_e=m_e\varphi(e)$ and omission $b$, set $w=\sum_{e\ne b}W_e$. It uses
\[
 P(b)\ \ge\ \frac{(q-1)^w}{\prod_{e\ne b}e^{m_e}},
\]
by $|\Phi_e(q)|\ge(q-1)^{\varphi(e)}$ and the primitive-part formula. For each rank it finds a power of 2 at which all the following comparisons hold.

* $q^{l-1}>2(2n+1)$ and $q^h>1440$.
* If $|\mathcal B|<5$, then $q^{h-1}>8(2n+1)(2n^2+n)\log_2 q$, using $N<q^{2n^2+n}$.
* The lower bound for $P(b)$ exceeds $q^n$ for every omission except the direct rank-four comparison in §2.
* For every nontop omission the two upper bounds in §3 for a different Lie characteristic are strictly smaller than the lower bound for $q^hP(b)$. The code cubes both sides and rounds each logarithm on the upper side up to the binary digit count of its argument.

The comparisons then hold for all larger real $q$. For the block product $w>n$ outside the special comparison. For the last two inequalities the code checks $h+w-8w_*/3\ge1$ and $h+w-5n/3\ge1$. The ratios of the power terms therefore grow at least as fast as $q$, while $\log(\alpha(q+1)^j)/q$ decreases for $\alpha\ge1,\ j>0,\ q\ge2$. The linear-log comparison in the second bullet is increasing in the required direction since $h\ge3$. The largest threshold was 512. For every smaller prime power still above the order cutoff, the code uses the exact primitive parts and checks the same comparisons individually. There were 471 such fields with their rank and type specified. The script also checks 1,316 alternating and 244 sporadic field inputs, the small remainder exceptions and the final type lists.
