# A large-rank argument for Kourovka 21.2

This is a mathematical argument accompanying [solution.md](solution.md), outside the Lean verification. The only bounded calculation here is the elementary estimate in §2, reproduced by `verify_large_rank` in [verify_bounds.py](../replay/verify_bounds.py).

**Claim.** Suppose $S$ is one of $L_n(q),U_n(q),B_n(q),C_n(q),D_n^+(q),D_n^-(q)$ with $n\ge160$. In the first two types $n$ denotes the natural dimension and in the other types it denotes the rank. If $|G|=|S|$ and $\omega(G)\subseteq\omega(S)$, then $G$ is simple.

Write $q=p^f$ and $N=|S|$. We use the simple projective versions of all these groups. In particular $B_n$ and $C_n$ have the same order. The ingredients from the literature are the [classical order formulas](https://nyjm.albany.edu/j/2015/21-40v.pdf#page=10), Zsigmondy's theorem, the maximal tori and adjacency criteria of [Vasil'ev and Vdovin](https://arxiv.org/pdf/math/0506294) (Lemmas 1.2–1.4, Propositions 2.1–2.4 and 3.1), and [Gorshkov and Staroletov, Lemma 10](https://arxiv.org/pdf/1804.00922#page=3) for an arbitrary finite group with a coclique. We do not use a recognition theorem requiring equality of prime graphs.

## 1. Many independent blocks

For $n/2<i\le n$, omitting $i=n$ in type $D^+$, let $R_i$ be the set of odd primes $r$ such that $\operatorname{ord}_r(q)=e_i$ with
\[
\begin{array}{c|c}
 L &i\\
 U &2i\ (i\ \mathrm{odd}),\quad i\ (4\mid i),\quad i/2\ (i\equiv2\bmod4)\\
 B,C,D^\pm &2i .
\end{array}
\]
In the unitary case this means $\operatorname{ord}_r(-q)=i$. All sets are nonempty by Zsigmondy, since $e_i>6$. They contribute to the simple group order, since the central divisor does not remove them. The sets are disjoint. A choice of one prime from each is a coclique in $S$, hence in $G$. Indeed in the linear and unitary cases a torus part supporting $R_i$ must have length divisible by $i$, so must have length exactly $i$. For the other types a signed part supporting order $2i$ must be a negative part of length $i$. Two such different lengths cannot fit.

By [the direct proof of the required part of Lemma 10](lemmas.md#1-a-coclique-and-a-single-chief-factor), for one such choice there is a quotient $X=G/K$ with $T\le X\le\operatorname{Aut}(T)$ for a nonabelian simple $T$. At least two primes of the choice lie in $T$. In any coclique of size at least three meeting $\pi(T)$, at most one prime divides $N/|T|$. In particular all but at most one prime of our choice occur in $T$ with full multiplicity. Moreover **all primes in all but at most one block** occur with full multiplicity. Otherwise use two offending primes from different blocks and one prime of $T$ chosen from a third block. There are more than enough choices for the third prime by the preceding observation.

## 2. Product estimate

For $e>2$ let $k_e(q)$ be the product of the full prime powers in $q^e-1$ at primes of order $e$ modulo which $q$ is being considered. Then
\[
 k_e(q)\ge \Phi_e(q)/e\ge q^{\varphi(e)}/(4e).
\]
For the first inequality, if an odd prime $r\nmid q$ with $h=\operatorname{ord}_r(q)$ contributes to $\Phi_e(q)$ for $e>h$, applying the lifting-the-exponent formula to $q^{hm}-1$ and Möbius inversion gives $e=h r^a$, $a>0$, with valuation one. Indeed the valuation on multiples of $h$ is a constant plus $v_r(m)$, whose divisor inversion away from $m=1$ is the indicator of positive powers of $r$. Thus $r$ divides $e$. For odd $q$ the only contribution of 2 for $e>2$ is a single factor 2 for $e$ a power of 2, by the 2-adic lifting formula, with $q^{2^a}+1\equiv2\bmod 8$ for odd $q$ and $a\ge1$. The removed product therefore divides $e$. For the second inequality expand $\Phi_e(q)$ by Möbius inversion and drop denominator factors $1-q^{-j}$. The remaining product is at least $\prod_{j\ge1}(1-2^{-j})\ge(1/2)(3/4)(1-\sum_{j\ge3}2^{-j})>1/4$.

Here $\varphi(e_i)\ge\varphi(i)$ and $e_i\le2n$. After omitting **any two** indices from $n/2<i<n$, the product of the remaining $k_{e_i}(q)$ exceeds $q^{28n}$. Through 999 the code sums the nonnegative weights
\[
 \max(0,\varphi(i)-\lceil\log_2(8n)\rceil)
\]
and subtracts the largest two, using integer arithmetic.

For $n\ge1000$ use only odd indices in this interval. There are between $n/4-1$ and $n/4+1$. The bound $\varphi(i)\ge i(1-\sum_{r\mid i,\ r\ {\rm prime}}1/r)$ gives
\[
 \sum_{i\ {\rm odd}}\varphi(i)
 \ge n^2/8-n/2-n\sum_{\substack{r\le n\\ r\ {\rm odd\ prime}}}
 \frac{n/(4r)+1}{r}
 \ge n^2/16-n/2-n\log n .
\]
Indeed $\sum_{j\ge3,\ j\ {\rm odd}}1/j^2<1/4$ by comparison to the telescoping sum of $1/(j^2-1)$. The sum of the reciprocals from 2 through $n$ is at most $\log n$. After two omissions and the penalty, the resulting exponent divided by $n$ is at least
\[
 n/16-5/2-\log n-(1/4+1/n)(\log_2(8n)+1).
\]
This exceeds 28 at 1000 and is increasing thereafter, as seen by differentiation. Since distinct blocks use disjoint primes, the product estimate applies to the order of $T$.

## 3. Determining the characteristic

For any prime $\ell\ne p$,
\[
 |S|_\ell\le q^{3n}. \tag{5}
\]
All nondefining factors together divide $\prod_{i=1}^n(q^{2i}-1)$. Put $z=q^2$, let $h$ be the order of $z$ modulo $\ell$ (take $h=1$ for $\ell=2$), and $a=\lfloor n/h\rfloor$. By lifting the exponent the $\ell$-part is $(z^h-1)_\ell^a(a!)_\ell\le z^n 2^n$, since for odd $q$ one has $q^2\equiv1\bmod 4$. This proves (5). The same argument gives $|\mathrm{GL}_a(r)|_p\le r^{3a}$ for $r\ne p$.

The coclique in $T$ has at least 78 vertices, excluding sporadic, Tits and exceptional groups by the independence bounds cited in §6 of [solution.md](solution.md). For a classical simple group in characteristic $\ell$, the order formulas give $|T|\le |T|_\ell^3$. For example the unitary correction factors $(1-u^{-2j})(1+u^{-(2j+1)})$ over a field of parameter $u$ are less than one, and in type $D^-$ the factor $1+u^{-m}$ is more than offset by $1-u^{-2}$ for rank $m\ge4$. The total degrees are respectively $m^2-1$, $2m^2+m$ and $2m^2-m$ for the linear or unitary, $B,C$, and $D$ families. Each is at most three times the defining-characteristic exponent. Thus a characteristic different from $p$ would give $|T|\le q^{9n}$, impossible.

If $T=A_m$, take $\ell=2$ for odd $p$ and $\ell=3$ otherwise. Then $2^{m/3-2}\le|T|_\ell\le q^{3n}$, so $m\le9n\log_2 q+6$. Among the full blocks in $T$ at most one can have a prime at most $m/2$, since two such odd primes from different blocks would give disjoint cycles. All remaining primes have multiplicity one. Their product is at most $\prod_{r\le m,\ r\ {\rm prime}}r\le4^m\le q^{18n+12}$, contradicting §2 after the two omissions. The primorial bound follows by induction. At $m=2k+1$ the primes strictly above $k+1$ divide $\binom{2k+1}{k}\le2^{2k}$ by symmetry of the central coefficients. At even $m>2$ use the previous odd integer.

Consequently $T$ is classical in characteristic $p$ and $|T|_p>q^{28n/3}$. In particular if $r\ne p$ divides $|K|$ and $r^a=|K|_r$, then
\[
 |\mathrm{GL}_a(r)|_p\le r^{3a}\le q^{9n}<|T|_p .
\]
By (4) in the main text, **each such $r$ must be adjacent in $S$ to every different prime in $T$**. We will use this for primes nonadjacent to $p$ and also for pairs of nondefining primes.

## 4. Restricting the type and field

Let $D$ be the largest exponent allowed by the order factors for $\operatorname{ord}_r(q)$ with $r\ne p$. Use the following table and put $|S|_p=q^\nu$.

| Type | $D$ | $c$ | $\nu$ |
|---|---:|---:|---:|
| $L_n$ | $n$ | $1/2$ | $n(n-1)/2$ |
| $U_n$ | twice the largest odd integer $\le n$ | $1/8$ | $n(n-1)/2$ |
| $B_n,C_n$ | $2n$ | $1/4$ | $n^2$ |
| $D_n^-$ | $2n$ | $1/4$ | $n(n-1)$ |
| $D_n^+$ | $2(n-1)$ | $1/4$ | $n(n-1)$ |

One has $cD^2(1-2/D)\le\nu\le cD^2(1+2/D)$. For $T$ over $u=p^b$ use $D',c',\nu'$ from the same table and put $\delta=f/b$. A primitive prime of $p^{bD'}-1$ belongs to $T$, by the top factor in the corresponding formula. When $D'>2$, it cannot be removed by the central divisor since the order of the field parameter modulo the prime is $D'$. Hence $bD'\le fD$ (if $bD'\le6$ the inequality holds directly). At $D'=2$ the odd primitive prime would survive the central divisor as well. In the present large-coclique case this small type is already excluded.

Use the levels $i>n/2$ of §1, restricting to odd $i$ for $U$. There are at least 40 levels, all with $e_i>D/2$. For all but at most one, choose a primitive prime $r$ of $p^{fe_i}-1$ lying in $T$, possible by §1. If $e'=\operatorname{ord}_r(u)$, then $fe_i\mid be'\le bD'\le fD<2fe_i$. Thus $e'=\delta e_i$. Distinct levels give distinct integers, so $D'\ge39$. The largest surviving level gives
\[
 \delta(D-4)\le D'\le\delta D.
\]
Since $\nu'\le\delta\nu$ we have
\[
 \delta\le \frac{c}{c'}\,\frac{1+2/D}{(1-2/D')(1-4/D)^2}
 < 1.15\,\frac{c}{c'} .
\]
The last bound uses $D\ge160$, $D'\ge39$.

For linear $S$, consecutive surviving indices imply $\delta$ is integral. For $B,C,D$ consecutive indices show $2\delta$ is integral. For unitary $S$ the surviving odd indices include two differing by 2 and thus of gcd one, so again $2\delta$ is integral. At the levels with $e_i>3D/4$, one has $e'>3D'/4$. For unitary $T$ this forces $e'\equiv2\bmod4$, since an exponent that large must come from $u^j+1$ with $j$ odd. For $T$ of type $B,C,D$ it forces $e'$ even, since an odd exponent divides a rank index at most $D'/2+1$. These congruences hold for every surviving top level. For $S$ linear or of type $B,C,D$, the top indices include every residue modulo 4 even after one omission. For example for $U$ versus a group of type $B,C,D$ the test is on $2\delta i$, with $i$ odd. All congruences here concern levels that actually survive in $T$.

Write $O$ just in the next table for the collection $B,C,D^\pm$. The possibilities are

| $S$ | $T$ | $\delta$ |
|---|---|---:|
| $L$ | $L$ | 1 |
| $L$ | $O$ | 2 |
| $U$ | $U$ | 1 |
| $O$ | $L$ | $1/2$ |
| $O$ | $O$ | 1 |

Indeed a top $i$ divisible by 4 excludes unitary $T$ from rows with nonunitary $S$. For $T$ in $O$ and nonunitary $S$, a top odd $i$ forces the multiplier of $i$ in $e'$ even. For unitary $S$ the bound excludes linear $T$, and $2\delta=1$ would give odd $e'$ for either remaining type. These tests and the displayed upper bound give exactly the table.

A primitive prime $s$ of $p^{fD}-1$ is nonadjacent to $p$ in $S$ by the torus criterion. By §3 it cannot divide $|K|$. It cannot divide $|\operatorname{Out}(T)|$ either, since $s>fD\ge bD'$ and $\operatorname{ord}_s(p)=fD>2b$. The outer order divides a product of $b$, the diagonal factor (dividing $u\pm1$ or 4), and a multiplier dividing 6. This convention includes the extra factor 2 in the field order for a twisted classical type. Thus $s$ occurs in $T$, giving **$D'=\delta D$**. The same reasoning forces inclusion in $T$ for any primitive prime of $p^{fe}-1$ known to be nonadjacent to $p$ in $S$ with $fe>2b$ and $fe>3$.

## 5. Eliminating smaller orders

* **Linear to linear.** The table and $D'=\delta D$ give the same degree and field.
* **Unitary to unitary.** The largest odd degree index agrees. An increase of degree violates the characteristic part. The only possible decrease is from even $n$ to $n-1$. A primitive prime of $p^{fe_n}-1$ for the even index $n$ has unitary length $n$ and is nonadjacent to $p$. It is forced into $T$ by §4 and cannot occur at degree $n-1$.
* **Linear to $B,C,D$.** Here $q=u^2$ and $D'=2n$. Only $D^-_n(u)$ fits the characteristic part. In this case
\[
 \frac N{|T|}=\frac{u^n-1}{q-1}\frac{\gcd(4,u^n+1)}{\gcd(n,q-1)} .
\]
A primitive prime $r$ of $p^{bn}-1$ divides this ratio and is too large for the field and graph factors of $\operatorname{Out}(T)$, with no contribution from the diagonal factor. Hence $r\mid |K|$. Its order modulo the field parameter $q$ is $n/\gcd(n,2)$. A primitive prime $s$ of $p^{f(n-1)}-1$ is nonadjacent to $p$ in the linear target, hence lies in $T$. No torus with a part of length $n-1$ can support $r$ as well, since $n/\gcd(n,2)$ does not divide $n-1$ and exceeds 1. This contradicts §3.

For the remaining cases put $l=D/2$. We have the prime $s$ of order $2fl$ for the base $p$ from §4, in $T$ and nonadjacent to $p$. The possible $T$ are $L_l(q^2)$, $B_l(q)$, $C_l(q)$, $D^-_l(q)$, $D^+_{l+1}(q)$. Their defining exponents relative to $q$ are $l(l-1),l^2,l^2,l(l-1),l(l+1)$.

* **$S=D^-_l(q)$.** Only the same group and the linear possibility have small enough characteristic part. For the latter
\[
 N/|T|=\frac{(q^2-1)\gcd(l,q^2-1)}{(q^l-1)\gcd(4,q^l+1)}<1,
\]
which is impossible.
* **$S=B_l(q)$ or $C_l(q)$.** The two candidates of exponent $l^2$ have the full order. Each smaller candidate leaves $p$-part $q^l=p^{fl}$ in $N/|T|$. The outer automorphism group's $p$-part is at most $8f<q^l$ by the formulas, so $p^a=|K|_p$ has $1\le a\le fl$. The prime $s$ cannot divide $|\mathrm{GL}_a(p)|$ since its order for the base $p$ is $2fl$. Now (4) forces $ps$, impossible.
* **$S=D^+_{l+1}(q)$.** Put $n=l+1$. For each smaller candidate the ratio $N/|T|$ contains a primitive prime $r$ of $p^{fn}-1$. Indeed the nondefining factors in $S$ before the central divisor are $(q^n-1)\prod_{i=1}^l(q^{2i}-1)$. Cancelling those of $B_l,C_l$ leaves $q^n-1$. For $D^-_l$ a further $q^l-1$ remains, and for $L_l(q^2)$ a further $q^2-1$ remains. The central divisor of $S$ divides 4. This $r$ cannot enter an outer factor of any candidate since $r>fn$ and $\operatorname{ord}_r(q)=n>2$, so $r\mid |K|$. A signed torus supporting $s$ requires a negative part of length $l$. That part cannot support $r$ since $n\nmid 2l$, and the remaining length 1 cannot support it either. This again contradicts §3.

Thus in every surviving case $|T|=N$. The almost simple quotient then has trivial kernel and is equal to $T$. This proves the claim.
