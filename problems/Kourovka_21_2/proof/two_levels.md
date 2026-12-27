# A larger finite bound and a two-prime argument

These are paper arguments with exact integer calculations. See [solution.md](solution.md) for notation, dependencies and the action lemma. They extend the finite order cutoff to $10^{60}$ and cover the remaining linear and unitary degrees, all negative even orthogonal groups, and positive even orthogonal groups of odd rank.

## 1. Extending the cutoff

By the alternating, rank-one and [exceptional and low-degree arguments](families.md), and the sporadic sieve, the types still needed up to a bound $B$ are $L_n,U_n$ for $n\ge4$, $B_n,C_n$ for $n\ge3$ and $D_n^\pm$ for $n\ge4$. The characteristic part $q^\nu$ divides the order, with $\nu$ as in [large_rank.md](large_rank.md). All these orders are at least $q^{15}/16$. For example the linear and unitary orders are at least $q^{n^2-1}/(2n)$, since the product of factors $1-q^{-i}$ for $i\ge2$ is at least $1-\sum_{i\ge2}2^{-i}=1/2$. The symplectic and orthogonal orders have degrees at least 21 and 28 respectively, central divisor at most 4 and the same elementary product estimate (for $D$ allow the last factor $1-q^{-n}$ separately). Thus it suffices to enumerate prime powers $q$ with $q^{15}\le16B$ and ranks with $q^\nu\le B$, then check the actual orders.

[classical.py](../replay/classical.py) computes an upper bound on the prime graph by listing the torus orders. For $L_n,U_n$ it uses every partition of $n$ with parts $i$, forms the product of $q^i-\epsilon^i$ with $\epsilon=1,-1$ respectively, and divides by $(q-\epsilon)\gcd(n,q-\epsilon)$. For $B,C,D$ it uses signed partitions and factors $q^i\pm1$. The parity of the number of plus signs in these factors is even for $D^+$ and odd for $D^-$. Divide by the projective central factor. These orders suffice because semisimple elements are contained in maximal tori. Every pair of prime divisors of a torus order is allowed.

For adjacencies with $p$, always allow 2. For other primes $r\ne p$ allow an edge if the order of $\epsilon q$ modulo $r$ is at most $n-2$ in the first two families. In the remaining types use the order of $q^2$ modulo $r$ and the bound $n-1$ for $B,C$ or $n-2$ for $D$. These criteria are from [Vasil'ev and Vdovin, §§1–3](https://arxiv.org/pdf/math/0506294). The code checks that the graph includes every edge in each available target profile.

On each remaining graph the code applies (3) of the main text, followed by the simple divisor enumeration, checking forbidden edges of $T$ when its profile is available. It tries every allowed outer index and applies (4) just with prime $d$. With $B=10^{60}$ it enumerates 3,497 classical labels. Of these, 44 are already covered by the table sieve or $L_4(2)\simeq A_8$. Every one of the other 3,453 gets a forced section and no proper candidate remains. [classical.json](../replay/classical.json) records the results. The repeated labels due to isomorphisms do not affect coverage. This **bound for all simple targets** relies on the family arguments as well as the finite computation. The smaller bound in §5 of the main text can be checked independently of the later family arguments.

## 2. Two primes forcing the characteristic part into an almost simple quotient

We now treat the following four rows with $n\ge4$, restricting $D^+$ to odd $n$. The rank or degree range $n\ge160$ was treated in [large_rank.md](large_rank.md). Assume $4\le n<160$ and $N>10^{60}$. Write $q=p^f$, $V=f\nu$ and $N_p=p^V$. Let $\lambda(i)=2i$ for $i$ odd, $i$ for $4\mid i$, and $i/2$ otherwise.

| Target | Two indices $e_1,e_2$ | $\nu$ |
|---|---|---:|
| $L_n(q)$ | $n,n-1$ | $n(n-1)/2$ |
| $U_n(q)$ | $\lambda(n),\lambda(n-1)$ | $n(n-1)/2$ |
| $D^-_n(q)$ | $2n,2(n-1)$ | $n(n-1)$ |
| $D^+_n(q)$, $n$ odd | $n,2(n-1)$ | $n(n-1)$ |

Let $D=\max(e_1,e_2)$. In each row $\operatorname{lcm}(e_1,e_2)=2\nu$. Choose primes $r_i$ of order $fe_i$ for the base $p$. The indices are at least 3, and the Zsigmondy exception $p=2$, $fe_i=6$ is below the finite cutoff in every applicable row, checked in [two_levels.py](../replay/two_levels.py). These primes have order $e_i$ for $q$, occur in $S$, and are nonadjacent to $p$ by the characteristic adjacency criterion. Each occurs in a single order factor at its required length, so $N_{r_i}\le q^n+1<N_p$.

Consider the first chief factor with $p$ in a bottom-up series. Neither $r_i$ can have occurred earlier. Otherwise, at its first factor the Sylow $p$-subgroup of full order $p^V$ acts freely on the nonidentity elements of a stabilized Sylow $r_i$-subgroup, as in the proof of (3). That subgroup is too small. If neither $r_i$ occurred at the first $p$-factor either, each would analogously act on a Sylow $p$-subgroup of that factor, of order $p^a$ with $a\le V$. This gives both $fe_i\mid a$ and hence $2V\mid a$, impossible. The two actions need not stabilize the same Sylow subgroup, since the order of a Sylow subgroup does not depend on its choice.

Thus the first $p$-factor is a single nonabelian simple $T$. Its conjugation quotient is $T\le X=G/K\le\operatorname{Aut}(T)$. Both $r_i$ are prime to $|K|$. Indeed the normal subgroup just below the factor has neither prime, and modulo that subgroup the kernel centralizes $T$, which contains a $p$-element. If $|K|_p=p^a>1$, the normalizer of a Sylow $p$-subgroup of $K$ surjects onto $X$. It contains elements of both orders $r_i$, each acting freely on the nonidentity elements of this Sylow subgroup. Again $2V\mid a$ is impossible. In particular
\[
 |X|_p=N_p,\qquad |X|_{r_1}=N_{r_1},\qquad |X|_{r_2}=N_{r_2}. \tag{9}
\]

## 3. Determining the characteristic of $T$

For these rows $N<2q^{2\nu+m}$ with $m=n-1$ in types $L,U$ and $m=n$ otherwise, and $m\le\nu/2$. Hence $N_p^5>N^2/4$. The largest prime power in twice any sporadic or Tits order is $2^{47}$ by the data, much too small for (9).

If $T=A_h$, (9) forces $h>6$ and $p^V\mid h!$. Thus $h>(p-1)V\ge\log_2 N_p>79$. Also $h!/2\le N<2^{1+5h/2}$, impossible. For example the largest $\lceil h/2\rceil$ factors already exceed the upper bound for $h\ge80$, since $40^{h/2}>2^{2+5h/2}$.

For a Lie-type $T$ in characteristic $\ell\ne p$, put $M=|T|_\ell=u^{\nu'}$ for $u=\ell^b$. A convenient bound is
\[
 |\operatorname{Aut}(T)|_p\le16 M^{3/2}. \tag{10}
\]
Here are details to make the constants explicit. After cancelling the central divisor against diagonal automorphisms, the nondefining factors together are at most $2u^{\nu'+m'}$, with $m'$ the excess of the order degree over $2\nu'$. This follows by the order products, using $\prod_{i\ge2}(1+2^{-i})\le\exp(1/2)<2$. Graph and field factors cost at most $6b$. When $\nu'/2-m'\ge1$, use $b\le u$. The exceptions are the following, directly from the order table. Detailed estimates are given in [the supplement](lemmas.md#3-details-on-the-order-estimates).

* For $L_2$ use $(u^2-1)_p\le2(u+1)$ and $b\le2\sqrt u$.
* For degree 3 or 4 linear or unitary groups use $2b[2(u+1)]^{m'}$. Indeed an odd prime of order $t>1$ for the signed parameter contributes from multiples of $t$, with the lifting factor bounded by the prime part of the factorial of the number of multiples. For $t=1$ use only indices starting at 2. At 2 use $(u^i-1)_2\le(u+1)2^{v_2(i)}$ for even $i$ and the direct bound for odd $i$. For order one the extra odd-prime factor divides the prime part of $m!$ with $m$ the degree, since the product of the indices $2,\ldots,m$ is $m!$. For order $t>1$ it divides the prime part of $\lfloor m/t\rfloor!$ and $\varphi(t)\lfloor m/t\rfloor\le m-1$. At 2 the even indices give total extra factor $(m!)_2$, again at most $2^{m-1}$. These estimates give (10) for both degrees.
* For $\mathrm{PSp}_4$ use $2b[4(u+1)]^2$ from the indices 2 and 4. This is at most $16u^6$ for $u\ge3$.
* For Suzuki and small Ree use $2bu$ and $b(u^2+1)$ respectively, by the coprime torus factors in the Suzuki order and $u^3+1=(u+1)(u^2-u+1)$ in the Ree order. In the latter $u$ is divisible by 3, so the two factors are coprime.

In the target, $N_\ell\le[2(q+1)]^{n-1}$ in types $L,U$ and $N_\ell\le[4(q+1)]^n$ in types $D$. For the former use the preceding lifting argument in general degree, with $\Phi_t(\pm q)$ bounded in absolute value by $(q+1)^{\varphi(t)}$. For $t>1$, $\lfloor n/t\rfloor\varphi(t)\le n-1$, and the extra prime part from the factorial is at most $2^{n-1}$. In type $D$ first enlarge to $\prod_{i=1}^n(q^{2i}-1)$. For odd $\ell$, the multiples of $t/\gcd(t,2)$ have total cyclotomic degree at most $n$, as $\varphi(t)\le t/\gcd(t,2)$. At 2 the extra factor is at most $2^n(n!)_2\le4^n$. This proves both bounds.

With $B(q)$ the corresponding upper bound, [two_levels.py](../replay/two_levels.py) checks that $q^{2\nu}>256B(q)^3$ beyond the order cutoff. It increases $q$ from 2 until the inequality first holds, checking $N\le10^{60}$ at every prior integer. The ratio increases because $2\nu>3m$. Since $M\le N_\ell$, (10) contradicts (9). Thus $T$ has characteristic $p$.

## 4. Comparing field parameters by primitive primes

Use $D',\nu'$ for $T$ over $u=p^b$ as in the other appendices. We have $bD'=fD$. If larger, a top primitive prime of $T$ cannot belong to $S$. If smaller, the top prime from (9) cannot belong to $T$ or to an outer factor, since it exceeds $fD$ and has order $fD>2b$ for $p$. Here $fD\ge4$, and $p=2$ forces $fD>6$ above the order cutoff. Thus the larger exponent in the comparison is never an exception, including the case $bD'=6>fD$. See [the exponent check](lemmas.md#2-primitive-primes-and-changes-of-field). Now
\[
 g=f\nu-b\nu'=v_p([X:T])\ge0,\qquad p^g\le6b.
\]
Diagonal automorphisms have order prime to $p$. All the ratios $\nu'/D'$ and $\nu/D$ are multiples of $1/4$ by the order tables. If $g>0$ then $g\ge fD/4$ and, writing $d=fD$, we have $p^d\le(3d)^4$. Thus $4\le d\le24$ and $p\le12$, since $2^{25}>75^4$ and $2^d/d^4$ increases thereafter. The verifier checks the 18 inputs still above the order cutoff against every candidate row with $D'\mid d$, finding no such $g$. It suffices throughout to list $\nu'/D'\le79.5$, since this is the maximum for the targets under consideration. This gives linear degree at most 160, unitary degree at most 319, $B,C,D^+$ rank at most 159 and $D^-$ rank at most 160, together with all exceptional rows.

We are left with $\nu'/D'=\nu/D$. The following two tests depend only on the row pair. A positive factor index $i$ in the code represents $u^i-1$, a negative one represents $u^{|i|}+1$. A multiplicative order $h>2$ is allowed for a minus-one factor if $h\mid i$, and for a plus-one factor if $h\mid 2|i|$ and $h\nmid |i|$. The extra triality factor contributes order 12 as well as 3 and 6. Orders 1 and 2 are always allowed conservatively.

1. For $e=e_1,e_2$, suppose $eD'\ge D$. Then the primitive prime of order $fe$ in (9) exceeds $b$ and 3, so it cannot enter via field or graph automorphisms. Its order for $u$ is the reduced numerator of $eD'/D$. This must be allowed by the order factors of $T$, with the diagonal possibilities already covered by 1 and 2.
2. Conversely let $3\le i\le D'$ be allowed for $T$. If $iD/\gcd(D,D')>6$ then $bi>6$, and a primitive prime of order $bi$ for $p$ occurs in $T$. Its order for $q$ is the reduced numerator of $iD/D'$, which must be allowed for $S$.

The finite row comparison in [two_levels.json](../replay/two_levels.json) has 546 target parameters, 3,295 equal-ratio comparisons and 859 remaining pairs. Apart from equal rows, the possibilities are $L_n$ versus $D_n^-$ in either direction, and $U_4$ versus $L_3$.

## 5. Last comparisons

For $S=D_n^-(q)$, $T=L_n(q^2)$ gives
\[
 N/|T|=\frac{(q^2-1)\gcd(n,q^2-1)}{(q^n-1)\gcd(4,q^n+1)}<1
\]
Indeed $(q^n-1)/(q^2-1)>n$ for $n\ge4,q\ge2$, first at $n=4$ and then by growth by a factor greater than $q$ at each step.
For $S=U_4(q)$ the remaining $T=L_3(q^2)$ has order greater than $q^{16}/4>2q^{15}>N$ in our range.

For $S=L_n(q)$, $T=D_n^-(u)$ with $q=u^2$, the ratio is
\[
 \frac N{|T|}=\frac{u^n-1}{q-1}\frac{\gcd(4,u^n+1)}{\gcd(n,q-1)}.
\]
Choose a primitive prime $r$ of $p^{bn}-1$, whose possible exponent-six exception is covered by the cutoff. Its order for $q$ is $n/\gcd(n,2)>1$, so it divides the ratio and cannot occur in the outer factor of $D_n^-(u)$. Thus $r^a=|K|_r>1$ and $r^a\le u^n-1$. We have $|\mathrm{GL}_a(r)|_p\le r^{3a}<u^{3n}\le |T|_p$ by (5) in [large_rank.md](large_rank.md). The prime $s$ of order $f(n-1)$ for $p$ in (9) occurs in $T$ since it cannot occur in the outer factor. A linear torus supporting $s$ requires a part of length $n-1$. The index $n/\gcd(n,2)$ neither divides $n-1$ nor fits the remaining single place. Thus $rs$ is absent in $S$, contradicting (4). Equal rows give $|T|=N$ and simplicity, completing the four cases.
