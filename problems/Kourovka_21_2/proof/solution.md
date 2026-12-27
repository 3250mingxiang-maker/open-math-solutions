# Kourovka 21.2 — affirmative argument, second audit edition

**Scope.** This is a computer-assisted proof using the classification of finite simple groups, published structural results and the indicated character-table data. [Supporting lemmas](lemmas.md) give a direct proof of the coclique reduction in large rank, the primitive-divisor conventions, the bounds for automorphism groups and the checks on isolated tori. The Lean checks are confined to the results specified in §8. For the independent calculations see [the separate implementation](../independent_audit.py) and [its results](../independent_results.json).

The central observation is that the bijection constrains the orders of sections in one direction, and counts of prime-power elements in the opposite direction. The latter gives a particularly strong bound on a quotient of order prime to the defining characteristic. The proof uses this to retain part of the defining-characteristic order in an almost simple quotient. It then compares element orders coming from maximal tori.

## What has been verified

| Scope | Evidence |
|---|---|
| Equivalence with Hall inequalities, spectrum inclusion, quotient counts, prime-power kernel bound, Sylow normality transfer, prime order and every simple target of order 60 | Checked in Lean 4 in [partial.lean](../replay/partial.lean) |
| All $\mathrm{PSL}_2(q)$, $q\ge4$ | Counting proof below, independent of classification and of the data |
| 129 individually listed targets, including the 26 sporadics | [sieve.json](../replay/sieve.json), with replay in [verify_bounds.py](../replay/verify_bounds.py) |
| All simple targets through $10^{12}$ | CFSG order enumeration, the preceding results and 22 further checks in [bounded.json](../replay/bounded.json) |
| All alternating targets | Proof below with finite arithmetic in [alternating_check.py](../replay/alternating_check.py) |
| $L_3(q),U_3(q),\mathrm{PSp}_4(q)$ and the exceptional families | [Proof and dependencies](families.md) with 1,883 additional finite cases and an exact comparison of order polynomials in [families.py](../replay/families.py) |
| Classical groups of sufficiently large dimension or rank | Further paper argument in [large_rank.md](large_rank.md), including the numerical bounds tested by the verifier |
| Extended cutoff $10^{60}$ and the remaining linear, unitary, negative even orthogonal and odd-rank positive even orthogonal cases | [Two-prime argument](two_levels.md), [classical.py](../replay/classical.py), [two_levels.py](../replay/two_levels.py) |
| Symplectic, odd orthogonal and even-rank positive even orthogonal groups left over | [Characteristic-part argument](last_rows.md), [last_rows.py](../replay/last_rows.py) |

The computations rely on the classification of finite simple groups (CFSG), the usual order and outer automorphism formulas, and the indicated table data. The Python programs verify integer calculations. They do not certify these inputs in a proof assistant. I make no priority claim for the arguments here.

## 1. Exact question and matching criterion

The [notebook](https://arxiv.org/pdf/1401.0300v51#page=178) asks about **simplicity** of $G$. The [local copy](../replay/original.lean) agrees with `FormalConjectures/Kourovka/21_2.lean` up to line endings. The notation $G\simeq S$ in the Lean statement (`G ≃ S`) is an equivalence of the underlying types. There is no homomorphism requirement. Mathlib's `IsSimpleGroup` requires nontriviality and that every normal subgroup be bottom or top. The definition `orderOf` uses the minimal period of the powers, which is the usual positive order here. See `Mathlib/GroupTheory/Subgroup/Simple.lean` and `Mathlib/GroupTheory/OrderOfElement.lean`. The utility import introduces no alternative definitions used by this statement.

Write $N=|G|=|S|$, $\omega(H)$ for the set of orders in $H$, and $c_H(U)$ for the number of elements with order in $U$. An up-set $U$ is closed under taking multiples. The desired bijection exists exactly when the group orders agree and
\[
 c_G(U)\le c_S(U)\qquad\text{for every up-set }U. \tag{1}
\]
Necessity follows by restriction. Conversely, for any set of source elements take the upward closure of their orders. The target elements counted on the right are precisely the neighbors of the set in the bipartite divisibility graph. Hall's theorem gives an injection and the cardinality equality makes it a bijection.

Every order in $G$ occurs in $S$ by taking a power of the image. This also holds for every section of $G$, since orders divide those of lifts. If $Q=G/H$, then
\[
 |H|c_Q(U)\le c_G(U)\le c_S(U). \tag{2}
\]
All lifts of each counted element have order in $U$. Write $m_S(r)=c_S(r\mathbb N)$. A quotient of prime order $r$ requires $m_S(r)\ge N(1-1/r)$.

For nonabelian simple $S$, $G$ has no normal Sylow $p$-subgroup for any $p$ dividing $N$. Indeed, the inverse images of the $p$-elements of $S$ are $p$-elements. More than $N_p$ such elements exist in $S$ because there are at least two Sylow $p$-subgroups, where $N_p$ denotes the $p$-part of $N$. A normal Sylow subgroup in $G$ would contain all of them.

In the prime graph of a group, distinct primes $r,s$ dividing its order are adjacent if $rs$ is an element order. We have only **edge inclusion** from $G$ into $S$. Thus a theorem assuming graph equality or spectrum equality cannot simply be applied.

## 2. Counterexample search

[extract_tables.py](../replay/extract_tables.py) reads integer class centralizers and prime power maps from [GAP CTblLib 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz). It checks the archive hash, ignores records it cannot parse fully, and uses $N/|C_H(x)|$ for each class size. Under iteration of the $p$-power map the tail before a cycle has length $v_p(|x|)$. The $p$-part decreases strictly until trivial, and powering is then invertible on the cyclic group generated by that power of $x$. This yields 1,591 direct profiles including 128 usable simple identifiers. The scripts check the class totals, order divisibilities, Cauchy's theorem and multiplicities modulo Euler's totient. They also cross-check overlapping profiles with independent alternating-group cycle counts and the $\mathrm{PSL}_2$ formula.

[explore.py](../replay/explore.py) uses integer capacities at the order vertices and arcs of capacity $N+1$ on divisibility edges. A cut of capacity below $N$ certifies failure. It uses cheap necessary conditions before invoking flow, and rescales quotient profiles by the fiber size for (2). For a direct product with a nilpotent cofactor of given order it suffices to try a product of elementary abelian Sylow groups. Componentwise, replacing a nonidentity $p$-element by one of order $p$ can only decrease the order under divisibility. Any matching for the original product would survive this replacement.

The [search log](../replay/search.json) covers 132 targets, 21 directed equal-order comparisons, 76,349 product candidates and 3,073 tests of smaller nonabelian simple quotients. These are candidate counts, including cases removed by early tests. Seven product profiles needed construction after the initial filters. No product passed.

* The equal-order match $G=\mathrm P\Omega_7(3)$, $S=\mathrm{PSp}_6(3)$ has **both** groups simple. The profiles show why one should not strengthen the conclusion to isomorphism.
* At order 168 the nonsimple table `2^3.7.3` has 56 elements each of orders 3 and 6, and 48 of order 7. The target `L3(2)` has only $56+48$ elements with order divisible by 3 or 7. The exact matching deficit is 56.
* The only smaller nonabelian simple quotient passing (2) in this sample is `L3(2)` for `U3(3)`, of orders 168 and 6,048. A kernel of order 36 has Sylow 2-subgroup of order 4. Since $168\nmid|\mathrm{GL}_2(2)|=6$, the action argument below forces order 14, absent in the target.

## 3. How to exclude all nonsimple sources for a fixed target

### Forcing one nonabelian simple section

Fix a chief series from the bottom of $G$. Suppose $rs\notin\omega(S)$, $N_r=r^a$, $N_s=s^b$ and
\[
 s^b\nmid r^i-1\quad(1\le i\le a),\qquad
 r^a\nmid s^j-1\quad(1\le j\le b). \tag{3}
\]
The first chief factor containing either prime must contain both. Otherwise factor out the subgroup just below it. Suppose the resulting minimal normal subgroup contains $r$ but not $s$. A Sylow $s$-subgroup of the quotient has full order $s^b$. It stabilizes some Sylow $r$-subgroup of that minimal normal subgroup, since the number of choices divides the latter's order and is prime to $s$. Its action on the nonidentity elements of this $r$-group is free. A nontrivial stabilizer would give commuting elements of orders $s$ and $r$ by taking powers. Thus $s^b\mid r^i-1$, a contradiction. Interchanging the primes handles the other case. This takes place in a quotient of $G$. All sections inherit the same exclusions by taking powers of lifts. If $P$ is the stabilized group and a nonidentity element of the acting group centralizes $x\in P\setminus\{1\}$, prime-order powers of that element and of $x$ still commute.

Such a factor is a single nonabelian simple group $T$. An abelian chief factor has only one prime, and two or more isomorphic direct factors would give order $rs$. Along a connected component of the edges (3), the first chief factors coincide. Conjugation on that section has image
\[
 T\le X=G/K\le\operatorname{Aut}(T).
\]
Indeed the section itself induces all inner automorphisms. If $|T|=N$ we are done.

### A second way to force a section

For $N_r=r$ let $P$ be Sylow of order $r$, and $e=[N_G(P):C_G(P)]\mid r-1$. Then
\[
 m_G(r)/N=(r-1)/(re).
\]
Each $r$-singular element has a unique subgroup of order $r$ in its cyclic group. In $C_G(P)$ each coset of the central $P$ has exactly one $r'$-element, by raising to the order of the coset and using coprimality. Thus each $P$ accounts for $(r-1)|C_G(P)|/r$ elements. Multiply by the number of conjugates.

If the chief factor containing $r$ is abelian, it is $C_r$. The conjugation action on it gives a cyclic quotient of order $e$. In detail, write the factor as $A/B$ with $P\le A$. Then $P\simeq A/B$, $A$ acts trivially and $G=A N_G(P)$ by the Frattini argument. Restriction to the normalizer has kernel $C_G(P)$. For a nonabelian factor the single power of $r$ already forces just one simple direct factor.

In four cases this argument replaces (3). The table lists all $e\mid\gcd(r-1,N)$ passing the $r$-singular bound. Each cyclic quotient fails (2).

| Target | $r$ | $m_S(r)$ | Possible $e$ | Obstruction |
|---|---:|---:|---|---|
| `L3(2)` | 7 | 48 | 3, 6 | $m_S(3)=56<112$ |
| `U4(2)` | 5 | 5,184 | 4 | $m_S(2)=14175<19440$ for a cyclic quotient of order 4 |
| `L3(5)` | 31 | 120,000 | 3, 5, 6, 10, 15, 30 | $m_S(3)=124000<248000$ and $m_S(5)=71424<297600$ |
| `U5(2)` | 11 | 2,488,320 | 5, 10 | $m_S(5)=2737152<10948608$ |

### Action on a Sylow subgroup of the kernel

Let $p^a=|K|_p>1$ and $P\in\operatorname{Syl}_p(K)$. Then either
\[
 |T|\mid|\mathrm{GL}_a(p)|,\quad\text{or}\quad
 pd\in\omega(S)\ \text{for every } d\in\omega(T)\text{ prime to }p. \tag{4}
\]
Indeed $N_G(P)$ maps onto $X$ by the Frattini argument. The image of $C_G(P)$ is normal in $X$. It either contains $T$ or centralizes $T$, since its intersection with $T$ is normal in the simple group $T$. The centralizer of $T$ in $\operatorname{Aut}(T)$ is trivial. In the trivial-image case $X$ is a quotient of a subgroup of $\operatorname{Aut}(P)$. If $P/\Phi(P)$ has dimension $h$, the kernel of the action of $\operatorname{Aut}(P)$ on this space acts freely on the $p^{h(a-h)}$ lifts of a fixed basis, since all lifts generate by the Burnside basis theorem. Thus
\[
 |\operatorname{Aut}(P)|\mid p^{h(a-h)}|\mathrm{GL}_h(p)|\mid|\mathrm{GL}_a(p)|.
\]
The last divisibility follows from $h(a-h)+\binom h2\le\binom a2$ and the product formula. In the other case lift an element of order $d$ to $C_G(P)$ and take a power of exact order $d$. Multiplication by a commuting element of order $p$ in $P$ proves (4).

### Replaying the sieve

[simple_orders.py](../replay/simple_orders.py) enumerates every possible nonabelian simple $T$ with $|T|\mid N$ using CFSG. It uses the characteristic part $p^{f\nu}$ of a Lie-type order to bound both the field exponent $f$ and rank, since $f\nu\le v_p(N)$. The small isomorphisms use one representative. The code uses a multiple of the outer automorphism order, which enlarges the search when an upper multiple is used. See [the small-parameter checks](supplement.md#simple-names-and-outer-factors) and [Byott, Tables 1–4](https://nyjm.albany.edu/j/2015/21-40v.pdf#page=10) for group orders and automorphism data. In Byott the numerators in Tables 1 and 3 must be divided by the divisor in Tables 2 and 4. Use the symplectic exception $(n,q)=(2,2)$ from Table 1, correcting the parameter typo in Table 2. The Tits group has half the order of $^2F_4(2)$ and outer order 2. See [the order estimates](lemmas.md#3-details-on-the-order-estimates).

[sieve.py](../replay/sieve.py) keeps all proper candidate orders containing the forced primes and checks spectrum inclusion when available. It tries every
\[
 j=[X:T]\mid\gcd(N/|T|,|\operatorname{Out}(T)|),\qquad |K|=N/(j|T|).
\]
For $j>1$ the Schreier theorem gives solvability of $X/T$, hence a quotient of $G$ of some prime order dividing $j$. It tests this necessary condition and (4). With no profile of $T$, it uses just the prime orders guaranteed by Cauchy's theorem.

Across the 129 targets there were 3,330 proper simple divisor candidates. The forced-prime test removed 3,178 and the spectrum test removed 34. For the remaining candidates 286 indices were tried. The prime quotient bound removed 36 and (4) removed 250. The verifier checks per target that these two tests account for every index. There were 125 applications of (3) and four of the cyclic argument. No assumption that $G$ splits over $K$ enters the sieve.

For the sporadic and Tits targets it suffices to keep just 29 nonedges from published cocliques, allowing all other edges and using only prime orders of the potential socle. See [the independent reduction](supplement.md#a-smaller-sporadic-check).

## 4. A counting proof for all $\mathrm{PSL}_2(q)$

Let $q=p^f\ge4$, $d=\gcd(2,q-1)$, $N=q(q^2-1)/d$. The three pairwise coprime block sizes are
\[
 M_1=q,\qquad M_2=(q-1)/d,\qquad M_3=(q+1)/d.
\]
Their product is $N/d$, **so for odd $q$ an extra factor 2 belongs to the even torus block**. Use $B_i$ for the full part of $N$ supported on the primes of $M_i$. Thus $B_1=q$ and $B_2,B_3\le q+1$.

Every nonidentity element has order supported in one block. There are $q^2-1$ nonidentity unipotents, from $q+1$ possible unique fixed lines and $q-1$ elements per line. The two semisimple types have orders dividing $M_2,M_3$ respectively. Counting unordered pairs of distinct rational eigenlines or conjugate nonrational eigenlines gives $q(q+1)/2$ and $q(q-1)/2$ cyclic tori, each contributing $M_i-1$ nonidentity elements. Every nonidentity semisimple element determines its eigenline pair uniquely, including projective involutions. The proportions are $d/q$ and $(M_i-1)/(2M_i)$, all strictly less than $1/2$. In fact a split pair determines the diagonal determinant-one subgroup, and for a nonsplit pair the norm-one subgroup of $\mathbb F_{q^2}^{\times}$ has order $q+1$. Divide both by the scalar subgroup of order $d$. A scalar multiple of a representative has the same eigenlines. An involution can have an extra symmetry interchanging its two lines, which does not change the pair count.

The bijection sends identity to identity since the preimage of identity must have order 1. It preserves the blocks on nonidentity elements, so the three totals agree exactly. In every quotient $Q=G/H$ each block still has proportion strictly less than $1/2$ by (2), using the up-set of orders divisible by any prime in the block.

Every nontrivial $Q$ must meet all three blocks. One block is impossible. With two and $|Q|$ even the counts sum to at most $|Q|-2$. With two and $|Q|$ odd they must both equal $(|Q|-1)/2$. Conjugation by a subgroup of prime order from one block acts freely on the other, since there is no mixed order. That prime divides $|Q|$ but cannot divide $(|Q|-1)/2$.

Suppose $1<H<G$ with $H$ normal, and write $Q=G/H$. Choose an element of prime order in $H$, in block $i$. Its centralizer has order at most $B_i$, since any other block in it would yield a mixed order. Its conjugacy class belongs to $H$ and excludes identity. Thus $|Q|<B_i\le q+1$. If $p\nmid|H|$ then $q\mid |Q|$ and $Q$ has other blocks, a contradiction. So $p\mid |H|$, and $H$ contains at least $N/q$ nonidentity $p$-elements.

In $Q$ a class of elements of order $p$ has size at least $|Q|/|Q|_p$. Every lift of every element of this class is a $p$-element since there are no mixed orders. Together with the contribution from $H$, this gives at least
\[
 \frac Nq+|H|\frac{|Q|}{|Q|_p}=(1+|H|_p)\frac Nq>d\frac Nq=q^2-1
\]
nonidentity $p$-elements, impossible. This proves simplicity. Equivalently, count orders divisible by $p$. They are exactly the nonidentity $p$-elements since $p$ is isolated. Their target proportion is $d/q\le 2/q$. The two disjoint collections just counted would have combined proportion at least $(1+p)/q$. This is the [isolated-prime lemma](../IsolatedPrime.lean) applied with $|S|_p=q$.

## 5. All orders through $10^{12}$

For the finite catalog, $|\mathrm{PSL}_2(q)|\ge q^3/3$ and $15000^3>3\cdot10^{12}$. The other ordinary types have characteristic exponent at least 3. The Suzuki type has characteristic 2. It therefore suffices to enumerate primes through 15,000 and field exponents with $p^f\le10^{12}$, then use the characteristic-part bound. Alternating degrees stop before 17. Sporadic orders and the Tits group are checked separately. The resulting 1,650 nonabelian simple labels split into 1,554 `L2` labels, 74 covered by the sieve and 22 additional cases. Small exceptional isomorphisms such as $\mathrm{PSL}_2(7)\simeq\mathrm{PSL}_3(2)$ use the other label.

For the 22, the only prime graph input required by `extra_check` is that no edge joins a prime of $R$ to a prime of $N/R$, with $\gcd(R,N/R)=1$. The values are

| Type | $R$ |
|---|---|
| $L_3(q)$ or $U_3(q)$ with $\epsilon=1,-1$ respectively | $(q^2+\epsilon q+1)/\gcd(3,q-\epsilon)$ |
| $\mathrm{PSp}_4(q)$ | $(q^2+1)/\gcd(2,q-1)$ |
| $\mathrm{Sz}(q)$ | $q^2+1$ |

For the first two rows these primes require an irreducible torus of full length, so all semisimple partners are accounted for by the displayed projective torus order. The characteristic is excluded by the characteristic adjacency criterion. No identification of the whole centralizer is needed. For the last row $R$ combines the two isolated odd torus types. See [Vasil'ev and Vdovin, §§1–4](https://arxiv.org/pdf/math/0506294) for the torus and adjacency criteria. The script allows every edge within either side. It applies (3), then tries all simple divisor orders and indices, retaining an explicit $(p,a,r)$ witness to (4) for each index that occurs. Only `U3(27)`, `S4(11)` and `S4(13)` need this last step. The abelian simple targets are covered independently by the prime-order argument.

## 6. Alternating groups

The sieve covers $A_5$ through $A_{28}$. Now let $S=A_n$, $n\ge29$. The primes $n/2<r\le n$ occur to exponent one. Distinct such primes are nonadjacent and neither divides the other minus one, since both are odd and their ratio is less than 2. There are at least two, by the finite check through 999 and the prime estimate below thereafter. By (3) all belong to the same simple section $T$.

For $29\le n<1000$, [alternating_check.py](../replay/alternating_check.py) enumerates all nonalternating simple orders dividing $999!/2$, then checks divisibility by $n!/2$ and inclusion of the required primes separately for each $n$. None survives. This works since the former order is a common multiple.

For $n\ge1000$ the independence number of the prime graph of $T$ is at least
\[
 \pi(n)-\pi(n/2)>\frac{3n}{10\log(n/2)}>\sqrt{2n}+1 .
\]
The first bound is [Gorshkov and Staroletov, Lemma 12](https://arxiv.org/pdf/1804.00922#page=3). The second follows at 1000 and then by monotonicity of $\sqrt n/\log(n/2)$. The sporadic and exceptional simple groups have independence number at most 12. For classical groups it is at most $\max(4,m)$ with $m$ the linear or unitary degree, or the symplectic or orthogonal rank, using the [revised prime graph Tables 2, 8 and 9](https://arxiv.org/pdf/math/0506294) and the bound in [Gorshkov and Staroletov, §3](https://arxiv.org/pdf/1804.00922#page=4). In defining characteristic $\ell$, $v_\ell(|T|)\ge m(m-1)/2$ but $v_\ell(n!)<n$. This contradicts the required $m>\sqrt{2n}+1$. Thus $T=A_t$, $n/2<t\le n$, with $t\ge29$ since the largest prime at most $n$ is at least 29. The 4 allows the degree-three exceptions such as $L_3(4)$. In the range at issue the coclique has more than 45 members, so this adjustment has no effect on the lower bound on $m$. The Tits group has only four prime divisors. A [second argument](supplement.md#coarser-independence-bounds) uses elementary clique covers instead of exact independence numbers. Lemma 12 uses the interval $(x,2x]$ for $x\ge20.5$ by [Rosser–Schoenfeld, Corollary 3, (3.8)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6).

Suppose $k=n-t>0$. Here $j\le2$ and $|K|=n!/(t!j)$. For $k\ge2$ a prime $p>k$ divides the product of the last $k$ numbers by the [Sylvester–Schur theorem](https://users.renyi.hu/~p_erdos/1934-01.pdf), and survives division by $j$. For $k=1$ take any prime of the kernel, which has order at least $n/2$. Only one of the $k$ numbers can be divisible by $p$, so $p^a=|K|_p\le n$. Hence
\[
 |\mathrm{GL}_a(p)|\le n^{\lfloor\log_2 n\rfloor}<t!/2.
\]
The second inequality is checked directly through 63. For $n\ge64$ the largest half of the factors in $t!$ give $t!/2>(n/4)^{n/4}/2\ge n^{n/8}/2>n^{\log_2 n}$.

Every integer $t\ge28$ is a sum of distinct odd primes avoiding any one specified prime $p$. The verifier uses subset sums of the odd primes through 79 with each possible omission to cover $[28,350]$. Continue adjoining eligible primes in order. From a current prime bound $x\ge79$ the next eligible prime $r$ is at most $2x$ by the same prime estimate, even after one omission. The covered interval has length at least $2x$ initially. Adding its translate by $r$ produces an unbroken interval of length at least $2r$. This proves the assertion indefinitely.

Let $d$ be the product of the primes in this representation of $t$. Disjoint cycles give order $d$ in $A_t$. Any permutation with order divisible by a squarefree product needs at least the sum of its prime divisors in letters. Assign each prime to one cycle of length divisible by it. For each cycle its length is at least the product of its assigned primes, hence at least their sum. Consequently $pd$ needs at least $t+p>n$ letters. This contradicts (4), proving $t=n$ and simplicity.

## 7. Assembly of the proposed proof

Suppose the hypotheses hold. A finite abelian simple target has prime order, and the source has the same order, so is simple. For a nonabelian target apply CFSG.

1. The sporadic groups and the Tits group occur in §3. Alternating targets are treated in §6. Section 4 handles linear degree two.
2. [The low-degree and exceptional cases](families.md) cover linear and unitary degree three, symplectic rank two and all exceptional families. The order formulas, including the small exceptional isomorphisms used to avoid duplicate names, are implemented in [simple_orders.py](../replay/simple_orders.py).
3. In the remaining classical types write $n$ for the linear or unitary dimension and otherwise for the Lie rank. [The large-rank argument](large_rank.md) handles $n\ge160$. For the remaining types [the finite classical sieve](two_levels.md) §1 handles every order through $10^{60}$, independently of that large-rank argument.
4. For $N>10^{60}$ and $n<160$, [the two-prime argument](two_levels.md) §§2–5 covers $L_n,U_n,D_n^-$ and $D_n^+$ of odd rank. It forces the full characteristic part of $N$ into an almost simple quotient. In [the remaining cases](last_rows.md), $B_n,C_n$ and $D_n^+$ of even rank, the count of unipotents gives the initial constraint on the quotient. Congruences on the characteristic part and primes from maximal tori reduce the possible different types to the table in §4 of that appendix. The action on a Sylow subgroup of the kernel rules out each such pair.

In each branch the conclusion is simplicity of $G$. In particular equal-order simple factors are accepted even when the type names differ. None of the arguments applies a recognition theorem that would require equality of spectra or equality of prime graphs.

**Verification boundary.** The proposed conclusion depends on the paper arguments in the linked appendices, the structural theorems cited there, the accuracy of the classification and character-table inputs, and the implementation of the finite reductions. The arithmetic checks alone cannot establish the universal quantifier. The main review points are the lists of torus factors, the passage from a coclique to a quotient with full prime powers, and the coverage of parameter and field bounds. The annotation of the original problem has not been changed.

## 8. Lean checks and reproduction

Run the following in the [replay directory](../replay/) with Python, SymPy, NetworkX and the reference Lean environment. The audit copy of the Lean output is [here](../lean_replay.log).

```powershell
python -B extract_tables.py
python -B explore.py
python -B sieve.py
python -B verify_bounds.py
python -B families.py
python -B classical.py
python -B two_levels.py
python -B last_rows.py
.\check.ps1 partial.lean
```

The archive is pinned by SHA-256 in `extract_tables.py`. For the arithmetic sieves, `fac` in `explore.py` checks the product of the factors and verifies their primality by trial division below 10,000 and the recursive Lucas criterion above it. In the latter case it finds an element of order exactly $r-1$ modulo each candidate $r$, with all factors of $r-1$ recursively certified. This also covers the six factors above $2^{64}$ encountered when auditing the finite field ranges. All Python checks after extraction can use the included `tables.json` without the archive. Keep Python assertions enabled. `check.ps1` invokes `lake env lean` in the reference repository on an absolute path to the attempt file, and writes no Lean source there.

The eight `#print axioms` reports in [the Lean replay](../lean_replay.log) contain only `propext`, `Classical.choice` and `Quot.sound`. The theorem `prime_power_kernel` proves the inverse-image bound used in the unipotent count argument. The theorem `sylow_normal_transfer` proves that a normal Sylow subgroup of the source forces Sylow normality in the target. For order 60 the Lean proof first rules out 6, 10 and 15 in a simple target by Sylow theory and transfer. In the source, a normal subgroup whose order is divisible by 2, 3 or 5 must contain at least 15, 20 or 12 elements of the respective prime order by the centralizer bound. Summing these disjoint contributions excludes every proper nontrivial divisor of 60.

The original eight-program Python replay is also available as [verify_all.py](../replay/verify_all.py). Run it with Python's bytecode output disabled using the same option as above. It rebuilds all eight sets of results in sequence and records the output in [verification.log](../replay/verification.log). The numerical reductions are computer-assisted mathematics. No result of Python execution is imported as an axiom into Lean.

Run these additional checks from the audit root containing the directories replay and patched.

~~~powershell
python -B independent_audit.py
.\replay\check.ps1 '..\IsolatedPrime.lean'
~~~

The independent program checks the endpoint inequalities, the sparse sporadic calculation and all the distinct last rows. It requires the first run's JSON files for comparisons. The Lean command checks a separate theorem for any isolated prime of a finite target satisfying the mass bound in §4. It rules out the prime dividing both the kernel and quotient. The matrix counts and the proof that every nontrivial quotient meets all three blocks are paper arguments. See [the Lean output](../lean_isolated.log).
