# Derangements in finite simple transitive permutation groups

**Theorem (Kourovka 21.28).** Let $G$ be a finite simple group acting faithfully and transitively on $\Omega$. Then the proportion $\delta(G)$ of elements fixing no point of $\Omega$ is at least $89/325$. The bound is sharp for the Tits group. The proof uses the classification of finite simple groups, published subgroup classifications, character tables and exact finite computations.

| Group or stabilizer | Argument |
|---|---|
| Abelian simple groups | Regularity in §1, checked in Lean |
| Alternating and sporadic groups | §3 and the Burness–Fusari result in §1 |
| $\mathrm{PSL}_n(q)$ | §§5, 8 and 9, with $2/7$ attained in the subspace case |
| $\mathrm{PSU}_n(q)$ | §§6–8, 10 and 13 |
| $\mathrm{PSp}_{2n}(q)$ | §§6–7, 11 and 14, with the remaining ranks 2–4 in §§16–19 |
| $\mathrm P\Omega_{2n}^{\pm}(q),\mathrm P\Omega_{2n+1}(q)$ | §§12 and 15, with irreducible stabilizers below rank 20 in §§16–19 |
| Suzuki, small Ree and Tits groups | §§2 and 8 |
| Other exceptional families | §§16 and 20–23, including the large Ree groups and both forms of $E_6$ |

For a projective group, reducibility refers to the inverse image of the stabilizer on the natural module. [Appendix A](Classical.md) matches classical geometric subgroups and triality images to the proof, [Appendix B](Exceptional.md) treats exceptional subgroup families, and [Appendix C](Certificates.md) gives the Weyl, lattice, normalizer and form arguments. Section 24 gives reproduction instructions. The numerical scan in §2 supplies the indicated small cases and the sharp example.

## 1. Statement and exact reduction

The [Kourovka Notebook, problem 21.28](https://arxiv.org/pdf/1401.0300v52#page=188) and the [formal statement](research/problem.lean.txt) ask for the same inequality. `FormalConjecturesUtil` imports Mathlib. The relevant definitions are in Mathlib's `GroupTheory/Subgroup/Simple.lean`, `Algebra/Group/Action/{Defs,Faithful,Pretransitive}.lean` and `SetTheory/Cardinal/Finite.lean`.

* `IsSimpleGroup` includes nontriviality. `FaithfulSMul` identifies two elements if they act alike everywhere. Thus the space has at least two points, even though `IsPretransitive` by itself allows the empty type.
* For any point $w$, the map $x\mapsto xw$ is surjective. The space is therefore finite. The subtype in the numerator is finite as well, so `Nat.card` counts actual elements and the denominator is positive.
* Put $H=G_w$. An element $g$ fixes $xw$ precisely when $x^{-1}gx\in H$. Hence the derangements are $D(H)=G\setminus\bigcup_{x\in G}xHx^{-1}$. If $H\le M<G$, then $D(M)\subseteq D(H)$. A maximal overgroup $M$ exists, and the coset action on $G/M$ is faithful because the normal core of $M$ is proper and $G$ is simple.
* In a transitive abelian action any element fixing a point fixes every point. Faithfulness then gives $\delta=1-1/|G|\ge1/2$.

`Reduction.lean` proves an equivalence with the **whole original proposition** on the left. On the right one needs exactly
\[
  89|G|\le325|D(M)|
\]
for every maximal subgroup of every noncommutative finite simple group. The statements `abelian_case`, `finite_space` and `reduction` were checked by Lean 4.36.0 with only `propext`, `Classical.choice` and `Quot.sound`. The right-hand side remains a proof obligation in Lean. The paper argument below addresses it using classification results.

The same file proves `class_mass` by orbit–stabilizer and `class_certificate` by injecting a disjoint sum of missed classes into the derangement set. Thus any list of pairwise nonconjugate representatives missing a stabilizer certifies the sum of the reciprocals of their centralizer orders as a lower bound. The conditional `four_class_bound` checks the centralizer sizes $50,10,13,13$ from the sharp example. It requires the classes and their properties as hypotheses. It neither constructs the Tits group nor checks the database in Lean. The same three standard axioms are the only dependencies of these additional Lean results.

Use [Burness–Fusari, *On derangements in simple permutation groups*](https://arxiv.org/pdf/2409.01043) (BF) for the sporadic groups, for maximal soluble stabilizers, and for the alternating subset estimate. Their Theorem A(ii) gives $2197/7425$ for the minimum over sporadic groups. Their Theorem B handles primitive simple actions with soluble stabilizers. These are external mathematical inputs.

## 2. Exact counterexample search

### Character tables

`atlas_scan.py` reads the [GAP Character Table Library 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/) without executing GAP code. The archive is pinned by SHA-256. If $c_i$ are the orders of centralizers in $G$ and $f$ is a class fusion $H\to G$, then
\[
  \delta(G,H)=\sum_{i\notin\operatorname{im} f}1/c_i .
\]
The script selects literal integer fusion vectors mapping just the identity class to 1, with a simple target of order at least 60 and at least one missing class. It checks all target class sums. When literal source centralizers are available it also checks the classwise divisibilities, integrality and mean one of the induced trivial character. This uses the library's identification of the groups and maps. It does not certify every entry independently or assume the scan covers all maximal subgroups. Different labels can encode equivalent actions.

The scan found 1,262 maps into 108 simple targets. Of these, 778 had source labels in the maximal lists and 896 had literal centralizer vectors for both groups. Selected low values follow. The [CTblLib manual, §3.7-1](https://www.math.rwth-aachen.de/homes/sam/ctbllib/doc/chap3_mj.html) describes the meaning of a stored Maxes list. We use its coverage only for the indicated targets and the checked fusions.

| Target | Source label or subgroup | Derangements | Group order | Proportion |
|---|---|---:|---:|---:|
| $\,{}^2F_4(2)'$ | `2^2.2^8:s3` | 4,921,344 | 17,971,200 | $89/325$ |
| $\mathrm{PSL}_3(2)$ | $S_4$ | 48 | 168 | $2/7$ |
| $\mathrm{PSL}_3(4)$ | $2^4:A_5$ | 5,760 | 20,160 | $2/7$ |
| $\mathrm{PSL}_5(2)$ | $2^4:A_8$ | 2,887,680 | 9,999,360 | $188/651$ |
| $A_8$ | $\mathrm{AGL}_3(2)$ | 5,824 | 20,160 | $13/45$ |
| McL | $2.A_8$ | 265,749,120 | 898,128,000 | $2197/7425$ |

The Tits equality can be read off particularly easily. The omitted classes have indices $8,14,17,18$ in the library, with centralizers $50,10,13,13$. Their reciprocal sum is $89/325$. All eight listed maximal subgroup labels for this group were tested.

### Weighted partitions

`explore.py` computes exact probabilities for $2\le n\le32$, $1\le k\le n/2$ and all 27 prime powers $2\le q\le64$. It tests every determinant type, omitting the two determinant types of $\mathrm{GL}_2(3)$ from the recorded rows after checking them separately. There are 13,215 recorded rows, including 6,911 for determinant one. One of those is $\mathrm{GL}_2(2)$, leaving 6,910 simple projective cases. The minimum was $2/7$ only for $(q,n,k)=(2,3,1),(4,3,1)$. For $k\ge2$ the determinant-one minimum in the search was $5374/13671$ at $(2,6,2)$. The script also checked 572 alternating subset actions, $5\le n\le48$, with minimum $13/36$ for $(n,k)=(6,1)$.

The state is the bit mask of subset sums of part sizes. On adding a part $d$, replace $B$ by $B\mathbin{\mathrm{OR}}(B\ll d)$. The alternating weights are the sum of ordinary and sign-weighted permutation probabilities. The matrix weights come from the torus model in §4 and the Fourier computation in §6. Total mass, integrality on each determinant fibre, and integrality after taking the central quotient for determinant one are checked. The computations use integer and rational arithmetic throughout.

### Direct enumeration independent of the torus model

`direct.py` constructs $A_5$ as even permutations, enumerates its entire subgroup lattice by adjoining one generator at a time and checks the cores of all 58 proper subgroups. Its minimum is $1/3$ at six subgroups. It also enumerates matrices directly in the seven groups $\mathrm{GL}_n(q)$ with $(n,q)=(2,2),(3,2),(4,2),(2,3),(3,3),(2,4),(3,4)$, checking lines and, for dimension four, planes on each determinant fibre. The field of order four is implemented modulo $X^2+X+1$. Every count agrees with the probability computation. For example the line counts in $\mathrm{SL}_3(2)$ and $\mathrm{SL}_3(4)$ are $48/168$ and $17280/60480$ before central quotient. A useful failed counterexample is $\mathrm{SL}_2(3)$ with $6/24=1/4$, below the target. Its projective group is $A_4$, which has a proper nontrivial normal Klein four subgroup, so this does not qualify.

## 3. Alternating groups

Let $H<A_n$ be a point stabilizer in the given action, and classify **its action on the natural $n$ letters**. We count even permutations in no conjugate of $H$. The finite computations for this section are in `alternating.py`.

### 3.1. Intransitive on the letters

Such an $H$ preserves a $k$-set with $1\le k\le n/2$. For $k<n/2$ use [BF, Proposition 2.2 and Lemmas 2.3–2.5](https://arxiv.org/pdf/2409.01043#page=7), or the direct subset computation for $5\le n\le 6$. For $n\ge7$ the fixed-set probability for $2\le k<n/2$ is at most $0.63$, and the natural action has derangement probability
\[
 d_n=\sum_{j=0}^n\frac{(-1)^j}{j!}-\frac{(-1)^n(n-1)}{n!}.
\]
Here $d_n\ge1/3$ for $n\ge5$, and $d_n<0.37$ for $n\ge7$ by the alternating-series bound. If $2k=n$, preserving the set also preserves the partition into the two halves, handled next.

### 3.2. Preserving a partition into equal blocks

Write $n=ab$ with $b\ge2$ blocks of $a\ge2$ letters. For $n\le13$ the finite enumeration below gives at least $2/5$ derangements. Suppose $n\ge14$. If $a=2$, the number of fixed letters must be even. The probability of exactly one or exactly three fixed letters under the uniform even law is $d_{n-1}+d_{n-3}/6\ge7/18$.

Let $a\ge3$. The probability of having a cycle of length $>n/2$ is
\[
 L_n=\sum_{n/2<j\le n}\frac1j+\frac{(-1)^n}{n(n-1)} .
\]
Indeed there is at most one such cycle, and only $j=n-1,n$ lack a freely variable residual sign. We use $L_n>0.65$ for $n\ge14$. Check $14\le n<64$ directly, then use $\log 2-1/n-1/(n(n-1))$ as a lower bound by integral comparison.

A long cycle in a block-preserving permutation traverses $r>b/2$ blocks and has length $r(a-t)$ for $0\le t<a/2$. The other $rt$ letters in those blocks are a union of cycles of lengths divisible by $r$. The probability that a uniform permutation of $rt$ letters has all cycle lengths divisible by $r$ is
\[
 C_r(t)=[z^t]\,(1-z)^{-1/r}=\prod_{i=1}^t\frac{i-1+1/r}{i}.
\]
Mark the long cycle and choose the auxiliary invariant $rt$-set outside it. In $S_n$ their expected number is $C_r(t)/(r(a-t))$ by ordinary subset counting. In $A_n$ this is unchanged for $r<b$, since at least $a$ letters are left free. For $r=b$ a factor of 2 suffices, with zero contribution for $t=0$ and $n$ even. Put
\[
 F(a,r)=\sum_{0\le t<a/2}\frac{C_r(t)}{r(a-t)},\qquad
 U(a,b)=\sum_{b/2<r<b}F(a,r)+2F(a,b)-\frac{2\,\mathbf1_{2\mid n}}n .
\]
A union bound gives $\delta\ge L_n-U(a,b)$.

Here are explicit bounds reducing this estimate to a small rectangle. Write $J_b=\sum_{b/2<r\le b}1/r$, $K_b=\sum_{b/2<r\le b}1/r^2+1/b^2$. The $t=0$ contribution is at most $(J_b+1/b)/a$. For $t\ge1$ and $r\ge2$ we have
\[
 C_r(t)\le \frac{2}{r}C_2(t)\le\frac{2}{r\sqrt{3t+1}} .
\]
The first inequality follows by keeping the first factor and enlarging the others. The second follows from $(1-1/(2t))^2\le(3t-2)/(3t+1)$ for $t\ge1$. Thus the terms with $t\ge1$ contribute at most $K_b$ using $C_r(t)\le1/r$ and $J_a\le1$, or at most $K_b\,4\sqrt{2/(3a)}$ by summing $t^{-1/2}$.

For $b\ge64$, $J_b\le\log 2+1/b$ by integration and $K_b\le2/b+1/b^2$, giving $U<0.28$. For $a\ge128$ use $J_b\le1$ and $K_b\le3/4$ (check $b=2,3$, and use $2/b+1/b^2$ thereafter). Again $U<0.28$.

The remaining 7,743 pairs $3\le a<128$, $2\le b<64$, $ab\ge14$ are checked exactly. Five pairs require a stronger test, namely $(3,5),(3,7),(3,9),(5,3),(7,3)$. For these and $n\le13$, generate the cycle types of the wreath product recursively. Each orbit of $r$ blocks contributes $r$ times the parts of a partition of $a$, given by the return permutation on one block. Conversely each such choice is realizable. Sum $2/\prod_i i^{m_i}m_i!$ over missing even types of multiplicities $m_i$. All the bounds for $n\ge14$ exceed $0.37$.

### 3.3. Primitive on the letters

An **isolated prime cycle** has odd prime length $p\le n-3$ and no other cycle length divisible by $p$. A power of the permutation is a single $p$-cycle, so [Jordan's theorem, as stated in Jones, Theorem 1.1](https://arxiv.org/pdf/1209.5169#page=1) excludes the permutation from every proper primitive subgroup of $A_n$.

For $8\le n\le31$, sum the weights of even cycle types with an isolated prime cycle. At $n=12$ we may also include a 9-cycle with all remaining cycle lengths coprime to 9, by Jones's Theorem 1.2. The bounds for $8\le n\le13$ are at least $13/45$. Even without Jones's extension, the prime calculation at $n=12$ gives $12029/42525>89/325$. For $14\le n\le31$ the minimum is $729517414/1915538625>0.37$ at $n=18$.

For larger $n$ let $E_p$ be the isolated-cycle event. Put $m=n-p$, $h=\lfloor m/p\rfloor$. Then
\[
 \Pr_{A_n}(E_p)=\frac1p\left(
 \prod_{i=1}^h(1-1/(pi))+
 \mathbf1_{m\bmod p\in\{0,1\}}\,(-1)^h\prod_{i=1}^h\frac{i-1+1/p}{i}
 \right).
\]
To see this, mark the $p$-cycle. On the remaining letters the ordinary and signed exponential generating functions excluding lengths divisible by $p$ are $(1-z^p)^{1/p}/(1-z)$ and $(1+z)(1+z^p)^{-1/p}$. Their sum counts the even law. For distinct $p,r$, marking both cycles gives the upper bound
\[
 \Pr(E_p\cap E_r)\le
 \frac{\mathbf1_{p+r\le n}+\mathbf1_{p+r\in\{n-1,n\}}}{pr}.
\]
For $32\le n\le255$ apply the first two Bonferroni terms over primes from a cutoff in $\{3,5,7,11,13,17\}$ through $n-3$, retaining the best lower bound. The smallest certificate exceeds $0.37247$ at $n=42,43$.

For a set of admissible odd primes write $S=\sum_p1/p$. The extra pair terms sum to at most $S/(n-1)$, since only one of $n,n-1$ is even and $1/(pr)=(1/p+1/r)/(p+r)$. The single probability is at least $(1-(H_h+1)/p)/p$ by the product inequality and the bound $1/p$ for the absolute signed correction when $h\ge1$ (the correction vanishes for $h=0$ here). Thus, with $H_h$ the harmonic sum,
\[
 \Pr(\text{some }E_p)\ge S-\frac{S^2}{2}-\frac S{n-1}
    -\sum_p\frac{H_{\lfloor n/p\rfloor-1}+1/2}{p^2}. \tag{1}
\]
For each interval $L\le n<2L$ with $L=2^8,\ldots,2^{15}$, use primes up to $L-3$ starting at $17,19,23,29,37,43,59,71$ respectively. Evaluate (1) using $2L-1$ in the harmonic sum and $L-1$ in the denominator of the pair correction. The script rounds outward to multiples of $10^{-10}$. The smallest certified lower bound exceeds $0.372077$.

Finally suppose $n\ge65536$. With $x=n^{2/5}$, partial summation and [Rosser–Schoenfeld (1962), inequalities (3.5)–(3.6)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) give
\[
 \sum_{x<p\le n-3}1/p
 \ge\log(5/2)-\frac{(5/2)1.25506-1}{\log n}-\frac3{n-2}>0.71 .
\]
Indeed, apply $y/\log y<\pi(y)<1.25506y/\log y$ to the integral and endpoint terms on $[x,n]$. Stop taking primes as soon as $S\ge0.71$. Since $x>84$, $S<0.73$. Each single probability is at least $0.895/p$, because $(2+0.6\log n)n^{-2/5}<0.105$ and decreases. The resulting bound $0.895S-S^2/2-S/(n-1)$ exceeds $0.37$.

### 3.4. Primitive groups in degrees 5, 6 and 7

The index of any proper subgroup of $A_n$ is at least $n$ by simplicity and the order comparison with $S_{n-1}$. Also $n$ divides $|H|$ by transitivity on the letters.

* For $n=5$, $|H|\le12$ is a multiple of 5 dividing 60. It misses the 3-cycles, of total proportion $1/3$.
* For $n=6$, Jordan excludes single 3-cycles. If 5 is missing from the order, the 5-cycles already give $2/5$. Otherwise, if 4 divides the order then $|H|=60$. The index-six action realizes $A_6$ as the index-two subgroup of $S_6$, so $H\simeq A_5$ has no element of order 4. In either case with 5 present, the types $(4,2)$ and $(3,1,1,1)$ give $1/4+1/9$.
* For $n=7$, $H$ cannot contain both orders 5 and 7. The normalizer of a Sylow 7-subgroup in $A_7$ has order 21. The number of Sylow 7-subgroups of $H$ would divide 360, be a multiple of 5, be at most $360/7$, and be 1 modulo 7. Thus it would be 15 and $|H|$ would be 105 or 315. Since the 5-normalizer in $A_7$ has order 20, these give 21 or 63 Sylow 5-subgroups. The latter violates the Sylow congruence and the former would already give $84+90>105$ nonidentity elements. Hence 5-cycles are absent. Together with the isolated 3-cycles this gives $1/5+1/9$.

This finishes $\delta\ge13/45$ for alternating groups. The value occurs at $A_8$ by the table computation. The estimates above also give $\min_H\delta(A_n,H)=d_n$ for $n\ge14$. The table computation gives the natural minimum for the recorded maximal labels at $9\le n\le13$. I make no claim here about uniqueness among all nonmaximal subgroups.

## 4. A shared counting model for linear and isometry groups

Use the following standard maximal-torus counting theorem of Niemeyer and Praeger, stated for the groups needed here in [Niemeyer, Popiel and Praeger, Theorem 2.2 and §2.2](https://arxiv.org/pdf/1205.1454#page=6). For a conjugacy-invariant test depending only on the semisimple part, its probability on the finite group is the Weyl-class weighted average of its probabilities on the corresponding rational maximal tori. The event may be empty, in which case both sides are zero. Eigenvalue multisets, including algebraic multiplicities, and determinants are such tests. One applies the theorem to joint events before conditioning. For additional cycle-index background see [Fulman–Guralnick, §2](https://arxiv.org/pdf/1303.5480#page=4).

Here is the resulting model. Write $\mu_m$ for the cyclic group of $m$th roots of unity over an algebraic closure, for $m$ coprime to the characteristic. Start with a uniform permutation of $n$ letters and sample the torus coordinates independently for its cycles.

* **Linear and unitary.** Set $\epsilon=1$ for $\mathrm{GL}_n(q)$ and $-1$ for the full isometry group $\mathrm U_n(q)$ over $\mathbb F_{q^2}$. Put $Q_j=q^j-\epsilon^j$. For each $j$-cycle take $x$ uniform in $\mu_{Q_j}$ and the $j$ eigenvalues $x,x^{\epsilon q},\ldots,x^{(\epsilon q)^{j-1}}$. These are obtained by following the Frobenius equations for a diagonal torus around the cycle. The cycle determinant has exponent $\sum_{a=0}^{j-1}(\epsilon q)^a=\pm Q_j/Q_1$, so it is uniform in $\mu_{Q_1}$. Condition the product on any specified determinant $b$. This leaves the permutation uniform. If $j<n$, this cycle's coordinate is still uniform and the remainder has a prescribed residual determinant. If $j=n$, conditioning can multiply a probability by at most $Q_1$.
* **Symplectic.** For $\mathrm{Sp}_{2n}(q)$ give the cycles independent fair signs, as in a uniform signed permutation. A $j$-cycle of sign $\eta$ takes $x$ uniform in $\mu_{q^j-\eta}$ and contributes the reciprocal pairs $\{x^{q^a},x^{-q^a}\}$ for $0\le a<j$. Repeated entries are retained. These are the positive and negative torus factors.

Split each $j$ into $j/d$ parts of size $d$, where $d$ is the orbit length of $x$ under raising to $\epsilon q$ in the first model, or of the unordered reciprocal pair under $q$ in the second. Thus $d\mid j$. The result records only the eigenvalue multiset, even if equal orbits came from different cycles. Say that $k$ is **attainable** when these parts have a subset summing to $k$.

For $\mathrm{GL}$, attainability is equivalent to having an invariant $k$-space. In each irreducible primary component, a composition series realizes every number of copies of the irreducible factor. Conversely the characteristic polynomial of an invariant subspace divides the original. For $\mathrm U$ a nondegenerate invariant $k$-space requires attainability of $k$ because its spectrum is stable under raising to $-q$. A totally isotropic $k$-space $W$ requires attainability of $n-2k$ from the unitary quotient $W^\perp/W$.

For $\mathrm{Sp}$ a nondegenerate invariant $2k$-space needs attainability of $k$ in rank units. Reciprocal pairing is forced, with even multiplicity at $1,-1$ because their primary components are symplectic. For a totally isotropic $k$-space, the quotient $W^\perp/W$ similarly needs rank $n-k$, equivalent by complementation to attainability of $k$. A degenerate invariant subspace has a nonzero invariant totally isotropic radical. Thus these tests, with the endpoint refinements below, suffice for every reducible stabilizer. Scalar centers preserve all subspaces, so the probabilities of the actual subspace events agree in the special groups and their projective quotients.

## 5. The linear subspace bound

**Claim.** In any determinant fibre of $\mathrm{GL}_n(q)$, for $n\ge3$ and $0<k<n$, the probability of no invariant $k$-space is at least $2/7$. For $n=2$ the claim holds for $q\ge4$.

### 5.1. Lines

For $n=2,3$ an irreducible characteristic polynomial is enough and is necessary to avoid a line. It requires a single cycle of length $n$, with coordinate outside $\mu_{q-1}$. In the prescribed norm fibre at most $\gcd(n,q-1)$ coordinates lie there. This gives
\[
 \frac1n\left(1-\frac{\gcd(n,q-1)}{(q^n-1)/(q-1)}\right).
\]
For $n=2,\ q\ge4$ this is at least $1/3$. For $n=3$ it is at least $2/7$ (check $q=2,3$ separately). Equality holds for determinant one at $q=2,4$ in dimension 3.

For larger $n$, use characters of the cyclic determinant group. If $\chi$ has order $e\mid q-1$, define
\[
 P_e(u)=\prod_{i\ge1}(1-u^e/q^{ie})^{(q-1)/e}.
\]
The expectation of $\chi(\det g)$ times the indicator of no linear factor, in the uniform full group, is the coefficient of $u^n$ in $P_1(u)/(1-u)$ for $e=1$, and in $P_e(u)$ otherwise. Indeed a marked $j$-cycle in the permutation generating function has weight $u^j/j$. Unrestricted determinant averaging gives weight multiplier $\mathbf1_{e=1}$. Excluding $x\in\mu_{q-1}$ subtracts $(q-1)\mathbf1_{e\mid j}/(q^j-1)$ because the cycle determinant there is $x^j$. Exponentiating gives the products above. Conditioning on $b$ means summing these coefficients over all characters with phases $\overline{\chi(b)}$.

For the trivial character, the absolute coefficients of $P_1$ are elementary symmetric functions of the positive entries $q^{-i}$ each repeated $q-1$ times, whose sum is 1. They decrease since $(r+1)e_{r+1}\le e_r$. The alternating partial sum is bounded below by the cubic truncation
\[
 \frac13\left(1-\frac1{q^2+q+1}\right).
\]
This follows by expanding the first three terms, or from the first three power sums. It suffices for $q=2$. For $q\ge3$ the main term is at least $4/13$. A nontrivial character contributes only if $e\mid n$, and with $m=n/e$ its absolute contribution is at most
\[
 \frac1{m!}\left(\frac{q-1}{e(q^e-1)}\right)^m\le \frac1{8(q+1)^2}.
\]
For $m\ge2$ use $e\ge2$. For $m=1$ use $e=n\ge4$ and $q^2+1\ge2(q+1)$. The total loss is at most $(q-2)/(8(q+1)^2)\le1/96$. This proves the line bound.

### 5.2. The other dimensions

Use complementation of part sums and suppose $2\le k\le n/2$. Let $c(n,k)$ be the largest hit probability over determinant fibres for fixed $q$, and put $C=5/7$ in this subsection. Induct on $n$. The cycle through a specified letter has uniform length $j\in[1,n]$. Charge $j\le k$ in full. For $j>k$, unless the orbit length $d$ is at most $k$, the remaining $n-j$ letters must supply $k$. For $k<n-j$ this costs at most $C$ by induction, at $n-j=k$ it costs 1, and for $n-j<k$ it costs zero. Charging the possible boundary once even if absent gives
\[
 n c(n,k)\le k+(n-2k)C+(1-C)+E_k .
\]
Here $E_k$ is a sum of error probabilities over lengths, before division by $n$. We can upper-bound all by applying the determinant penalty $q-1$, including lengths where there is no penalty. For $d=1$ and $d=2$ respectively the contributions are at most
\[
 (q-1)\sum_{j\ge3}\frac{q-1}{q^j-1}
 \le\frac{q(q-1)}{q^3-1}\le\frac27,\qquad
 (q-1)\sum_{r\ge2}\frac{q^2-q}{q^{2r}-1}
 \le\frac{q^3}{(q+1)^2(q^2+1)}\le\frac14 .
\]
Successive summands decrease at least geometrically. For $3\le d\le k$, use at most $q^d-1$ coordinates of degree $d$ and $j=dr$ with $r\ge2$. This gives at most $(q-1)/(q^d-1)\le1/(2^d-1)$ per $d$. The sum for $d\ge3$ is at most $2/7$. Thus $E_2\le2/7+1/4<4/7$ and $E_k\le4/7+1/4<1$ for $k\ge3$. Both fit the allowance $(2C-1)k-(1-C)=(3k-2)/7$, proving the claim.

## 6. Interior dimensions for unitary and symplectic actions

Put $C=236/325$. I claim that the probability of attainability is at most $C$ whenever $2\le k\le n-2$, for both models and every unitary determinant fibre. The use of the **inner** range is important for the induction. In small fields attainability of 1 can have probability greater than $C$.

For $j>k$ define
\[
 e_j(q,k)=\sum_{d\mid j,\ d\le k}\frac{q^d+1}{q^j-1}.
\]
This bounds the chance that the coordinate of a $j$-cycle, unconditioned, splits into parts of size at most $k$. For the unitary group, at most $q^d-(-1)^d$ coordinates have orbit length dividing $d$. For the symplectic group let $s=\gcd(2,q-1)$. The probability of orbit length dividing $d\mid j$ is
\[
 B_{j,d}=\begin{cases}
 \frac12\left(\frac{q^d-1}{q^j-1}+\frac{q^d+1}{q^j+1}\right)&j/d\ \text{odd},\\
 \frac12\left(\frac{2q^d-s}{q^j-1}+\frac{s}{q^j+1}\right)&j/d\ \text{even}.
 \end{cases}
\]
Indeed the coordinate must belong to $\mu_{q^d-1}\cup\mu_{q^d+1}$. For odd quotient the two groups match their respective signs, with the intersection already included. For even quotient both belong to the positive torus, and only their intersection is possible for the negative torus. In either case $B_{j,d}\le q^d/(q^j-1)$.

Complement so that $k\le n/2$. Mark a cycle through a specified letter. For each length $j$ give it the following upper bound on the conditional hit probability, where $m=n-j$.

| Condition | Upper bound |
|---|---|
| $j\le k$ | $1$ |
| $j>k,\ m\ge k+2$ | $C+(1-C)e_j(q,k)$ |
| $j>k,\ m=k,k+1$ | $1$ |
| $j>k,\ m<k$ | $\min(1,e_j(q,k))$, multiplying $e_j$ by $q+1$ first for a unitary $j=n$ |

In the second row, unless the marked cycle splits sufficiently, the residual permutation must hit $k$. For every value of the coordinate the residual model has the appropriate determinant condition, and both $k$ and $m-k$ are at least 2, so induction applies. In the last row the residual size is insufficient. The average of these bounds over $1\le j\le n$ is what `classical.py` checks.

All error terms decrease in $q\ge2$, even with the last-coordinate multiplier, since $j\ge d+1$ and $(q+1)(q^d+1)/(q^j-1)$ decreases after dividing by $q^j$. For $4\le n<64$, the script checks all $k$ at $q=2,3$, with the $q=3$ bounds covering every $q\ge3$. Only the following cases at $q=2$ need the exact part calculation.

| Model | $(n,k)$ | Exact probability of missing $k$, minimized over determinant types |
|---|---|---:|
| Unitary | $(4,2)$ | $19/45$ |
| Unitary | $(5,2)$ | $21/55$ |
| Unitary | $(6,2)$ | $752/2079$ |
| Unitary | $(6,3)$ | $202/385$ |
| Unitary | $(8,2)$ | $221879/603075$ |
| Symplectic | $(4,2)$ | $2347/5355$ |

For $n\ge64$ the baseline sum is at most $k+(n-2k)C+2(1-C)$. Its slack below $nC$ is $(2C-1)k-2(1-C)$. For $j\ge33$ and $j>k$ every proper divisor is at most $\lfloor j/2\rfloor$, giving $e_j(2,k)\le4\cdot2^{-\lfloor j/2\rfloor}$ by summing a geometric progression. The tail sum is at most $T=16/2^{16}$. The last row only occurs for $j\ge33$. Its errors total at most $3T$, using monotonicity even for the determinant penalty. Add
\[
 (1-C)\left(T+\sum_{j=k+1}^{32}e_j(2,k)\right)
\]
for the second row. For $k=2$ the combined error is below $0.345547$ against slack above $0.356923$. For all $k\ge3$, summing over $4\le j\le32$ with $k$ replaced by $j-1$ inside $e_j$ gives error below $0.310139$ against slack above $0.809230$. These decimal inequalities are checked as rational comparisons. This completes the induction.

### Reproducing the exact part computation

For each $d$ attach a variable $z$ counting parts of size $d$ and compute a separate weight series $\exp(\sum_{r\ge1} b_r z^r/r)$. A cycle of length $dr$ contributes $r$ such parts if its orbit length is $d$. In the linear and unitary models, twisted by a determinant character of order $e$, the logarithmic coefficients are
\[
 b_r=\frac1{dQ_{dr}}\sum_{t\mid d}\mu(t)Q_{d/t}\mathbf1_{e\mid rt}.
\]
This is Möbius inversion on the orbit length. Restricting the coordinate to $\mu_{Q_{d/t}}$ repeats a uniform determinant $rt$ times, giving the indicated test. For the symplectic model replace $b_r$ by $\sum_{t\mid d}\mu(t)B_{dr,d/t}/d$. The exponential follows from the ordinary permutation cycle formula. Its coefficients satisfy $w_0=1$ and $i w_i=\sum_{r=1}^i b_r w_{i-r}$. Combining the factors while recording subset sums gives the algorithm of §2.

If $b$ is the $a$th power of a fixed generator of the determinant group, the sum of the conditioning phases for characters of order $e$ is the Ramanujan sum $\sum_{d\mid\gcd(a,e)}d\,\mu(e/d)$. Scaling all eigenvalues by a norm-one scalar in the unitary case, or a nonzero field scalar in the linear case, shows that a nonzero twisted coefficient at dimension $n$ requires $e\mid n$. Thus it suffices to take $a$ through the divisors of $\gcd(n,Q_1)$, the largest divisor representing the determinant-one probabilities.

## 7. Endpoint subspaces for the isometry groups

### 7.1. Nondegenerate lines in the unitary group and planes in the symplectic group

Let $D_n$ be the probability of **no part of size 1**, before any determinant conditioning. In the unitary case use $D_n^{(e)}$ for the same expectation weighted by a determinant character of order $e$. Use $e=1$ for the symplectic case. By excluding the relevant coordinates in the cycle formula,
\[
 \sum_{n\ge0}D_n^{(e)}u^n
 =(1-u)^{-\mathbf1_{e=1}}\exp\left(-\sum_{j\ge1}\frac{\beta_j^{(e)}u^j}{j}\right),
 \qquad
 \beta_j^{(e)}=\begin{cases}
 (q+1)\mathbf1_{e\mid j}/(q^j-(-1)^j)&\mathrm U,\\
 B_{j,1}&\mathrm{Sp}.
 \end{cases} \tag{2}
\]
Here $D_0^{(e)}=1$ for every character. Fourier conditioning on a zero-dimensional remainder therefore enforces the identity determinant.

**Large fields.** For $q\ge11,\ n\ge4$, the probability the underlying permutation has no fixed letter is at least $1/3$. Subtract the probability of any longer cycle yielding parts of size 1 by bounding its expected count, including the unitary determinant correction at $j=n$. The loss is at most
\[
 \sum_{j\ge2}\frac{q+1}{j(q^j-1)}+\frac{q(q+1)}{4(q^4-1)}
 \le\frac{q}{2(q-1)^2}+\frac{q(q+1)}{4(q^4-1)}
 <\frac13-\frac{89}{325}.
\]
For $n=2,3$ use a single $n$-cycle. In the unitary model at most $n$ coordinates in the prescribed determinant fibre belong to $\mu_{q+1}$, giving $(1-n(q+1)/Q_n)/n$. In the symplectic model the lower bound is $(1-B_{n,1})/n$. Both suffice for $q\ge11$.

**Refinements for small fields.** We can add disjoint events for which the semisimple test alone gives no conclusion.

* In $\mathrm U_n(q)$, allow one norm-one eigenvalue $\lambda$ with a single Jordan block of size $m\ge2$, requiring no size-1 part on the complement. Its only eigenline is singular. Indeed the fixed vector for the unipotent block lies in the image of $u-I$, which is perpendicular to the fixed space of the isometry $u$. No other eigenline can be nondegenerate, since a nondegenerate eigenline must have norm-one eigenvalue. The mass in $\mathrm U_m(q)$ of this block for specified $\lambda$ is $1/((q+1)q^{m-1})$, from the one-part partition in the [unitary conjugacy-class formula of Fulman, §3, pp. 13–14](https://arxiv.org/pdf/math/9712239#page=13). Equivalently the norm-one units centralizing the block in the truncated polynomial algebra have order $(q+1)q^{m-1}$. Summing over all $\lambda$ contributes, for each character of order $e$, the additional term
\[
 \sum_{\substack{2\le m\le n\\e\mid m}} q^{1-m}D_{n-m}^{(e)}.
\]
  The multiplication of masses follows by counting orthogonal decompositions with stabilizer $\mathrm U_m\times\mathrm U_{n-m}$. The primary component is uniquely determined, and the character on the first block is $\chi(\lambda^m)$.
* In $\mathrm{Sp}_{2n}(2)$, allow a single unipotent block of size 4 on a nondegenerate summand, with no rank-1 part elsewhere. There is no nondegenerate invariant plane in the block, since that would split it as an invariant direct sum. Primary decomposition prevents a plane from mixing this block with the complement, where no plane is available. The additional mass is $D_{n-2}/4$. At $n=3$ add also a single block of size 6 with mass $1/8$. To check these masses in $\mathrm{Sp}_{2h}(2)$, count with a fixed complete isotropic flag and its dual completion. Its stabilizer consists of upper unitriangular symplectic matrices in an adapted basis. The first $h$ superdiagonal entries are independent uniform bits, and the remaining entries of that diagonal mirror the first $h-1$. Indeed those $h$ entries give an additive homomorphism onto $\mathbb F_2^h$, with elementary adjacent shears paired with their duals, and a middle transvection, mapping to its basis. All must be 1 to have one Jordan block, as is seen by taking the $(2h-1)$st power of the strictly upper triangular part. Each such element preserves a unique complete flag, so summing over all isotropic flags gives mass $2^{-h}$. The decomposition count now uses the symplectic direct product in place of the unitary one.

For $q=2,3,4,5,7,8,9$ the function `ends` of `classical.py` evaluates (2) with these additions for $2\le n\le51$, excluding the nonsimple small parameters $\mathrm{PSU}_2(2),\mathrm{PSU}_2(3),\mathrm{PSU}_3(2),\mathrm{PSp}_4(2)$. Over the unitary determinant types the weakest lower bound is $5/16$. For symplectic groups it is $489/1700$. The rank-one symplectic group is the linear group in dimension two.

To check every larger $n$, let $R=3/2$. The sum of the absolute coefficients of the exponential factor in (2), weighted by $R^j$ in degree $j$, is at most
\[
 \exp\left(6\sum_{j\ge1}(3/4)^j/j\right)=4096 ,
\]
since $0\le\beta_j^{(e)}\le6\cdot2^{-j}$. Put $E=4096(2/3)^{48}$. For $n\ge48$ the trivial coefficient differs from $D_{48}$ by at most $E$, by summing the tail of the exponential. Each nontrivial coefficient has absolute value at most $E$. For $n\ge52$, retaining only the two unitary block sizes 2 and 3, or just size 4 in the binary symplectic case, therefore gives the respective bounds
\[
 \big(D_{48}-(q+1)E\big)(1+1/q+1/q^2),\qquad
 (D_{48}-E)(1+\mathbf1_{q=2}/4).
\]
Use the appropriate model for $D_{48}$ in each expression. The script checks all seven field sizes. The minima of these lower bounds exceed $0.3217$ and $0.2939$ respectively.

**Symplectic lines.** For $q\ge3$ the unrefined absence of a rank-1 part already excludes an eigenline, and the preceding calculation used no block additions for these $q$. At $q=2$ it suffices to exclude the eigenvalue 1. Its cycle probabilities are $\tfrac12((2^j-1)^{-1}+(2^j+1)^{-1})=2^j/(4^j-1)$. The resulting avoidance series is $(1-u)^{-1}\prod_{i\ge1}(1-u/2^{2i-1})$. The positive entries of that product have sum $2/3$, so the alternating partial sums are at least $1-2/3$ as in §5.1.

### 7.2. Maximal totally isotropic unitary subspaces

Let $k=\lfloor n/2\rfloor$. For an invariant $W$ of this dimension the spectra on $W$ and its conjugate dual must occur together, leaving dimension at most one. Every odd orbit under $x\mapsto x^{-q}$ of length $j\ge3$ is already a single orbit under $x\mapsto x^{q^2}$, so it must have even multiplicity. A cycle of odd length $j>n/2$ with full orbit length $j$ violates this condition. At $j=n/2$ odd we may also count exactly one $j$-cycle with full orbit. Its permutation probability before imposing full orbit is $(1-1/j)/j$.

For odd $j\ge5$ the full-orbit probability is at least $9/10$, except that we use a separate estimate for a conditioned $j=n=5$. Indeed the failure fraction is bounded by
\[
 \sum_{d\mid j,\ d<j}\frac{q^d+1}{q^j+1},
\]
with the extra factor $q+1$ for $j=n$. At $j=5$ unconditioned this is at most $3/33$. At $j=7,9$ even the conditioned bounds are at most $9/129$ and $36/513$. For $j\ge11$ bound by $(q+1)\sum_{d\le j/3}(q^d+1)/q^j$, decreasing in $q$ and bounded by $3(2^{\lfloor j/3\rfloor+1}+\lfloor j/3\rfloor)/2^j<1/10$.

For $n=4m-1,4m$ with $m\ge2$ the sum of the eligible cycle probabilities is $\sum_{r=m+1}^{2m}1/(2r-1)$. At $n=4m+1,4m+2$ we gain $1/(4m+1)$ and lose at most $1/(2m+1)^2$. For $m=2$ the first sum is $1/5+1/7$. For $m\ge3$ it exceeds $(H_{2m}-H_m)/2\ge37/120$, since $H_{2m}-H_m$ increases. Multiplication by $9/10$ suffices.

The small dimensions admit direct checks.

* For $n=3$ use a single cycle. Then the lower bound is $(1-\gcd(3,q+1)/(q^2-q+1))/3\ge2/7$ for $q\ge3$. At $n=2$ a totally isotropic line exists only if the two eigenvalues form a conjugate-dual pair, or a norm-one eigenvalue is repeated. Two distinct norm-one eigenvalues therefore suffice. In the two 1-cycles their conditional probability is at least $1-2/(q+1)$, giving at least $3/10$ for $q\ge4$ including the cycle weight.
* $n=4$ use the 3-cycle, giving $(1-(q+1)/(q^3+1))/3\ge2/7$ for $q\ge3$. For $q=2$ it gives $2/9$. Add cycle type $(2,1,1)$ with different coordinates on the two singletons, of mass $(1/4)(2/3)$. The 2-cycle determinant is uniform and its eigenvalue occurs twice because $\mu_{2^2-1}=\mu_3$. The two different singletons have odd multiplicities, impossible for a maximal isotropic plane.
* $n=5$ the 3-cycle gives at least $2/9$, and a full 5-cycle gives at least $(1-9/33)/5$ after conditioning. At $n=6$ exactly one 3-cycle with full orbit and a full 5-cycle give disjoint contributions of at least $(2/9)(2/3)$ and $(9/10)/5$.

### 7.3. Totally isotropic symplectic spaces of dimensions $n-1,n$

A negative $j$-cycle with $j>n/2$ and full Frobenius orbit of size $2j$ contributes a self-reciprocal irreducible factor of multiplicity one. The residual spectrum cannot repeat it. It cannot enter the characteristic polynomial of the isotropic space, since then the dual quotient would repeat it. It would therefore have to fit in the symplectic middle quotient of dimension at most 2. This is impossible for $j\ge2$.

For $x\in\mu_{q^j+1}$, failure of full orbit means $x=\pm1$ or $x\in\mu_{q^d+1}$ with $d<j$ and $j/d$ odd. In fact inversion acts as the half-turn on any nontrivial Frobenius orbit on which it is a power of Frobenius, except for $x=\pm1$. For powers of two $j$ the failure probability is $s/(q^j+1)$. Otherwise just sum $(q^d+1)/(q^j+1)$ over the indicated proper divisors, which also includes the exceptional roots. This gives success at least $4/5$ for $j=2$, $2/3$ for $j=3$ and $9/10$ for $j\ge4$ (check $4,5,6$ directly and use the geometric bound of §7.2 without the determinant factor for $j\ge7$).

For $n\ge6$ this gives at least $(9/20)(H_n-H_{\lfloor n/2\rfloor})\ge(9/20)(37/60)>89/325$. For $n=3,5$, summing the same length-specific bounds with weights $1/(2j)$ gives at least $1/5+1/9$ and $1/9+9/80+9/100$, respectively. At $n=4$ the 3- and 4-cycles give $1/9+9/80$. Add exactly one 2-cycle, negative and full, of probability at least $(1/4)(1/2)(4/5)$, leaving two singletons. At $n=2,\ q\ge3$ only the Lagrangian case is still needed. A negative full 2-cycle gives at least $1/5$. Two singletons of opposite signs with the negative coordinate outside $\{\pm1\}$ give at least $(1/2)(1/2)(1-2/(q+1))\ge1/8$. That irreducible quadratic occurs once and there is no middle quotient. This completes the subspace arguments.

## 8. Low rank and the two twisted rank-one families

Assume throughout that $H$ is maximal and nonsoluble, by §1 and BF. If a cyclic torus of order $t$ has weight $w$ in the maximal-torus averaging formula, it contributes at least
\[
 w\left(1-\frac{\gcd(t,|H|)}t\right) \tag{3}
\]
to the probability that the semisimple order does not divide $|H|$. Every such element is a derangement by Lagrange's theorem. Contributions for distinct torus types can be added because the average is over disjoint outcomes of the sampling model. For a central quotient one can work upstairs and test the order **modulo the center**. In particular (3) does not require that all the elements counted be regular.

### 8.1. $\mathrm{PSL}_2(q)$

By [Dickson's list as given in Theorem 3.4 here](https://arxiv.org/pdf/1506.06794#page=14), the remaining possibilities are $A_5$ or subfield groups $\mathrm{PSL}_2(r),\mathrm{PGL}_2(r)$ with $q=r^a$, $a\ge2$. The two projective torus orders are $t_\pm=(q\pm1)/\gcd(2,q-1)$, each with weight $1/2$. The nonsplit torus uses the norm-one kernel, and the split torus the diagonal matrices of determinant one.

For the subfield groups the order divides $r(r^2-1)$. If $a$ is even then $t_+$ is coprime to this order. Indeed common primes with $r^2-1$ must divide 2, and $t_+$ is odd. If $a$ is odd, $\gcd(t_+,r^2-1)\le r+1$, since $r^a+1$ is congruent to $r+1$ modulo $r^2-1$. The ratio $(r+1)/t_+$ is at most $1/3$ for $r=2$ and at most $2/(r^2-r+1)\le2/7$ for $r\ge3$. Thus (3) suffices.

For $A_5$ the only possible nonidentity orders are 2, 3 and 5. Since the two torus orders are coprime, at most $1+2+4=7$ nonidentity torus coordinates in total have these orders. Hence the lower bound is $1-9/(2t_-)$ when $t_-\ge7$. In the remaining cases $q=4,5,9$ are alternating groups, and $q=7,13$ have group order prime to 5. For $q=11$ the nonsplit torus gives $1/6$ from order 6, and the nonidentity unipotents give $2/11$ more. The latter count is $(q+1)(q-1)$ since each fixes a unique projective point.

### 8.2. Dimension three, linear and unitary

Here use the subgroup lists of [Andruskiewitsch–Carnovale–García, Theorems 3.6–3.8](https://arxiv.org/pdf/1506.06794#page=14) and [Montanucci–Zini, §2](https://backend.orbit.dtu.dk/ws/portalfiles/portal/216803560/JACO_Montanucci_Zini.pdf#page=4). The long-cycle projective torus has weight $1/3$ and order
\[
 t=(q^2+\epsilon q+1)/\gcd(3,q-\epsilon)
\]
in the notation of §4. All its prime divisors are 1 modulo 3 and it is coprime to $q(q^2-1)$. These facts follow from the order of $q$ or $-q$ modulo the prime, with the single possible factor 3 removed. If $t\nmid |H|$ formula (3) gives $2/7$ immediately.

The lists give the following order tests. The point, line, triangle and conic groups outside the Singer normalizer have orders supported on $q(q^2-1)$ and possibly 3. The Singer normalizer and the Hessian groups are soluble. The exceptional nonsoluble groups have orders among $60,168,360,720,2520$, so their common divisor with $t$ is at most 7. For a subfield group of dimension three over parameter $r$ with $q=r^a$, $a\ge2$, including an index-three extension or a unitary subgroup in a linear group, the only part sharing primes with $t$ divides $r^2\pm r+1$. Indeed $r^2-1\mid q^2-1$. Hence the common divisor is at most $q+\sqrt q+1<t$ for $q\ge7$. Dimension-two subfield groups only use factors of $q(q^2-1)$. For $q<7$ this leaves the possible failures of the order test at $\mathrm{PSL}_3(2),\mathrm{PSL}_3(4),\mathrm{PSU}_3(3),\mathrm{PSU}_3(5)$. Their respective minima over the maximal subgroup labels from CTblLib are $2/7,2/7,39/112,25/63$. I use the tabulated maximal subgroup and class-fusion data for these exceptions. The only repeated labels in these four lists are $S_4$ at $L_3(2)$ and $2^4:A_5$ at $L_3(4)$. All those subgroups miss 7, giving $2/7$ regardless of the embedding.

### 8.3. Suzuki and small Ree groups

Use [Carnovale–Costantini, Sections 3 and 5](https://arxiv.org/pdf/1906.11685) for the subgroup and torus lists. The respective pairs of cyclic tori have orders $t_\pm=q\pm\sqrt{2q}+1$ in Suzuki groups and $t_\pm=q\pm\sqrt{3q}+1$ in small Ree groups. The two weights per group are $1/4,1/4$ or $1/6,1/6$, respectively, from the rational Weyl groups of orders 4 or 6. See also [BF, Lemma 4.11, cases 1–2](https://arxiv.org/pdf/2409.01043#page=28) for the corresponding counts. The small parameter satisfies $\,{}^2G_2(3)'\simeq\mathrm{PSL}_2(8)$.

For Suzuki, $q\ge8$, the only nonsoluble possibility is a subfield subgroup with $q=r^a$, $r\ge8$, $a\ge3$ odd. Both $t_\pm$ divide $q^2+1$, so are coprime to $r(r-1)$. Their common divisors with the subgroup order divide $r^2+1<t_-$. Each prime divisor of $t_\pm$ is at least 5 since $q$ has order 4 modulo it. Equation (3) gives at least $2/5$.

For Ree, $q\ge27$, the nonsoluble options are $2\times\mathrm{PSL}_2(q)$ and subfield groups with $q=r^a$, $r\ge3$, $a\ge3$ odd. The torus orders divide $q^2-q+1$, coprime to $q(q^2-1)$ here. Their common divisors with a subfield group order divide $r^2-r+1<t_-$, using $| {}^2G_2(r)|=r^3(r^3+1)(r-1)$. Both strict inequalities in this paragraph and the preceding one follow from $t_->q/2$ in the indicated subfield ranges. All torus primes are 1 modulo 6. Thus the two terms in (3) give at least $2/7$.

## 9. Irreducible stabilizers in the linear groups

This section treats $\mathrm{PSL}_n(q)$, using the subgroup classification. It uses, in particular, the order theorem in the [November 2026 preprint of Burness and Wang](https://arxiv.org/pdf/2611.15410) (BW). The size comparison below addresses the distinction between containing a classical group and preserving a form.

Let $n\ge4$, $q=p^a$, $z=(n,q-1)$, and take $H$ maximal in $\mathrm{PSL}_n(q)$, with inverse image $K$ in $\mathrm{SL}_n(q)$. Exclude $(n,q)=(4,2)$ by $A_8$. Use [Aschbacher's theorem and the descriptions in Praeger, §4](https://arxiv.org/pdf/1412.0814#page=5). The reducible case was handled in §5. Work with the full preimage $K$ for eigenvalue and order tests. If the test is on the projective order it is explicitly indicated.

### 9.1. Weights of long cycles

For $j>2$ denote by $P_j$ the product, with full multiplicities, of the prime powers in $q^j-1$ whose primes $\ell$ have $\operatorname{ord}_\ell(q)=j$. These primes are $1\bmod j$. On a $j$-cycle the projection of the coordinate to its cyclic $P_j$-part is uniform even with determinant fixed, since $(P_j,q-1)=1$. A nontrivial such part forces a degree-$j$ irreducible. For $j>n/2$ the corresponding mass is $(1-1/P_j)/j$ and these contributions add over $j$. An order test on the coordinate gives a test on the order of the matrix since the eigenvalue order divides that order.

Call a divisor **qualifying for $j$** if it is a primitive prime $\ell>2j+1$ or a product of two primitive primes, allowing repetition. The classification input is [Guralnick–Malle, Lemma 2.1, Theorem 2.2 and Table 1](https://agag-malle.math.rptu.de/~malle/download/unitrip.pdf#page=4) (GM). In particular $P_j=1$ only for $(q,j)=(2,6)$, and $P_j=j+1$ or $2j+1$ only in the explicit short lists there.

For odd $j\ge5$, a coordinate whose order has no qualifying divisor has $P_j$-part of order 1 or $2j+1$. If the latter prime occurs then $P_j\ge(2j+1)^2$ by the GM list, and otherwise $P_j>2j+1$. Thus the qualifying mass including the cycle weight is at least $2/(2j+1)$. This also holds for $j=3$ except $q=2,4$. For even $j$ with $P_j>2j+1$, the proportion of nonqualifying coordinates is at most $3/(2(j+1))$. Indeed, if both small primes occur it is at most
\[
 \frac{3j+1}{(j+1)(2j+1)} .
\]
If just one occurs, the complementary factor after removing one copy of it is at least $j+1$. If neither occurs the bad fraction is $1/P_j$.

Two useful numerical facts are proved by `linear.py` below degree 64 and by the estimates below thereafter.

1. Summing $2/(2j+1)$ over odd $n/2<j\le n$, $j\ge5$, beats $89/325$ except for $n=4,5,6,10,14$.
2. Let $b$ be any proper prime divisor of $n$ (so $b<n$). Sum $1/(j+1)$ for even $j$ and $2/(2j+1)$ for odd $j$, over $n/2<j\le n$ with $b\nmid j$, omitting $j=6$. If $b=2$ and $j=n/2$ is odd, also add $(1-1/j)2/(2j+1)$. This sum is always at least $2/7$ for $4\le n<64$ and exceeds $89/325$ thereafter.

Indeed, with $J_n$ as in §3, the odd harmonic sum over the long interval is at least $(J_n-2/n)/2$ by the alternating-series estimate. Reducing the weights from $1/j$ to at worst $1/(j+1)$ loses at most $2/n$ by telescoping. Hence for $n\ge64$ the first sum exceeds $(\log 2)/2-7/(2n)$. This also suffices for $b=2$. For $b\ge3$ the multiples cost $J_{n/b}/b\le(\log 2)/b+1/n$, leaving at least $(2/3)\log2-4/n$.

### 9.2. Extension fields, subfields and forms

**Extension field ($\mathcal C_3$).** We have $K\le\mathrm{GL}_{n/b}(q^b).b$ up to conjugacy for a prime $b\mid n$. If $b=n$ the group is soluble. Otherwise for $j>n/2$ with $b\nmid j$, a primitive prime $\ell$ is larger than $b$ and cannot divide any $q^{bi}-1$ with $i\le n/b$. Zsigmondy and the congruence of $\ell$ justify the second sum in §9.1. For its boundary term take exactly one $j$-cycle, $j=n/2$ odd, with a primitive prime in its order. Its probability is at least the term stated, since the residual permutation must avoid a $j$-cycle. The square of the element has a degree-$j$ factor of multiplicity one, as squaring does not kill the primitive prime and all other cycles are shorter. But squares in this extension group are $\mathbb F_{q^2}$-linear. Their characteristic polynomial over $\mathbb F_q$ is the product of a polynomial and its field conjugate, so every odd-degree irreducible has even multiplicity. This proves the boundary exclusion.

**Subfield ($\mathcal C_5$).** Here $K$ is contained up to scalars in $\mathrm{GL}_n(p^{a/b})$ with $b\mid a$ prime. For every $j>n/2$ take a primitive prime of $p^{aj}-1$. Its order for $q$ is $j$ and for $p^{a/b}$ is $bj>n$, so it is absent from $K$. The only failure of existence here is $(q,j)=(4,3)$. For $n\ge5$ even omitting 3 the sum of $1/(j+1)$ suffices (at $5,6$ use $j=4,5$, and for $n\ge7$ use $\lceil n/2\rceil/(n+1)$). For $n=4$ use $j=3,4$ unless $q=4$, treated in §9.4.

**Forms ($\mathcal C_8$).** For a bilinear similitude the eigenvalues are stable with multiplicities under $x\mapsto c/x$ for some scalar $c$. A unique irreducible orbit of odd length $j>1$ must be stable under this involution, which commutes with Frobenius and hence acts on that orbit as a cyclic shift. It must act trivially, impossible since $x^2=c$ has at most two roots. Use the $b=2$ sum of §9.1 for even $n$, including the boundary as before. For odd $n$ use the first sum, adding $j=3$ for $n=5$ with ordinary primitive-prime mass at least $2/7$. For a quadratic form use its polar form. A nonzero proper radical was already handled by reducibility.

For a unitary similitude write $q=s^2$. Now $x\mapsto c/x^s$ with $c\in\mathbb F_s^\times$ preserves the spectrum and squares to $q$-Frobenius. On a unique full orbit of length $j$ it is a shift whose square is shift by 1. Thus $j$ must be odd and $x^{s^j+1}=c$. For $n/2<j<n$ a uniform coordinate has probability at most $(s-1)/(s^j-1)$ to satisfy the latter condition. The probability of a short orbit is at most $\sum_{d\mid j,\ d<j}(q^d-1)/(q^j-1)$. At $j=3$ the two bounds sum to at most $1/7+1/21$. At $j\ge4$ use $1/(2^j-1)$ and $\sum_{d\le j/2} q^d/(q^j-1)\le 1/10$. Thus at least $4/5$ of the coordinates on each of these lengths are excluded. For $n\ge5$ the sum of $1/j$ on that open interval is at least $2/5$ (check $5,6$ directly, then count terms using $j\le n-1$, or use the increasing even subsequence $H_{2m-1}-H_m$). For $n=4$ add $j=4$ with any primitive prime, contributing at least $1/5$.

### 9.3. Other geometric groups and the almost simple case

For $\mathcal C_2,\mathcal C_4,\mathcal C_7$ the linear factors have dimensions at most $n/2$, and any permutation factor has degree at most $n$. For $j>n/2$ a primitive prime cannot come from a linear factor, and in $n!$ only $j+1$ can occur among the primitive primes, with multiplicity at most one. Thus no qualifying order can occur. In $\mathcal C_6$ the dimension is $r^c$ for a prime $r\ne p$. Apart from scalars and $r$-powers the order divides $|\mathrm{Sp}_{2c}(r)|$. Here $r$ itself cannot furnish a primitive prime if $c\ge2$, while for $c=1$ any occurrence of $r=n$ as a primitive prime requires $j=n-1$ and the normal extraspecial group's projective exponent is $r$ for odd $r$. In that case $r$ may also divide the symplectic factor, so we give a separate justification below. The factors $r^i\pm1$ for $i<c$ are at most $n/2+1$, and for $i=c$ only $j+1$ can occur, at most once since it exceeds $n/2$ and is odd.

When $c=1$, $n=r\ge5$ is odd. We need only odd lengths in the first sum of §9.1, adding the odd length 3 if $n=5$ and $q\ne2,4$. The possible $j=n-1$ is even and is never used. At $n=5,\ q=2,4$ the scalar field does not contain a primitive fifth root of unity, which is required by the central commutator subgroup of the extraspecial 5-group. Thus $\mathcal C_6$ presents no additional case. For $i<c$ and $n$ odd, the bound $r^i+1\le n/2+1$ is in fact $<j+1$ since $j>n/2$.

It remains to justify exclusion of qualifying orders in the nongeometric almost simple case $\mathcal S$. The lengths we need are odd $j\ge3$, and $j=4$ at $n=5,6$, $j=8$ at $n=10$, $j=14$ at $n=14$. None occurs with its indicated dimension in GM Table 1. If a qualifying divisor occurs, take a power of the element to realize exactly that order. GM Theorem 2.2 implies one of the following.

* The group preserves an extension field or a proper subfield structure. Those cases have been handled.
* It contains $\mathrm{SL}_n(q)$, impossible, or one of $\mathrm{Sp}_n(q),\Omega_n^{(\pm)}(q),\mathrm{SU}_n(\sqrt q)$ on the natural module.

For the second point we use a size check, given next. This avoids assuming that containment by itself implies preservation of the form. Each of the latter groups, when defined in the relevant irreducible representation, has order at least $q^{n(n-1)/2}/4$ for $n\ge4$, by the classical order formulas. For example the even orthogonal factor after extracting $q^{n(n-1)/2}$ is at least $(1-q^{-n/2})\prod_{i\ge1}(1-q^{-2i})/2\ge1/4$. The other types have at least this bound using the same product inequality. We compare with $|K|=z|H|$.

Use [BW, Theorem 1 and Tables 1–2](https://arxiv.org/pdf/2611.15410#page=2) for the maximal projective subgroup $H$. The fully deleted permutation module in their case (i) has an invariant nondegenerate bilinear form induced by the dot product. The normalizer preserves it up to scalars by absolute irreducibility and uniqueness up to scalar, so §9.2 applies. The case $|H|<q^n$ is immediately small enough since $4zq^n\le q^{n(n-1)/2}$ (for $n=4$ use $4(q-1)\le q^2$).

Here are details for the tabulated cases, writing $H_0$ for the simple socle, so $|H|\le|\operatorname{Aut}(H_0)|$.

* In BW Table 1 the linear rows for $n\ge4$, apart from $L_4(2), L_4(3), L_4(7)$, give the following conservative upper bounds. Include also $(24,2)$ with $H_0=\mathrm{PSp}_4(7)$ and $|\operatorname{Aut}(H_0)|=7^4(7^2-1)(7^4-1)=276595200$. Here $z=1$ and $4\cdot276595200<2^{276}$. The comparison $4z|\operatorname{Aut}(H_0)|<q^{n(n-1)/2}$ with these bounds is checked in `linear.py`.

| $(n,q)$ | Socle(s) in the table | Upper bound |
|---|---|---:|
| $(16,3)$ | $A_{12}$ | 479001600 |
| $(12,7)$ | Suz | $10^{12}$ |
| $(11,2)$ | $L_2(23),M_{24}$ | 245000000 |
| $(10,3),(10,2)$ | $M_{12},M_{22}$ respectively | 190080, 887040 |
| $(6,7),(6,13)$ | $U_4(3)$ | $10^8$ |
| $(6,3)$ | $M_{12}$ | 190080 |
| $(5,3)$ | $L_2(11),M_{11}$ | 7920 |
| $(5,7),(4,13)$ | $U_4(2)$ | 51840 |

  The bounds use standard group and outer automorphism orders (also tabulated in the [ATLAS and CTblLib](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/)). At $L_4(3)$ the listed $L_3(4)$ has automorphism group order prime to 13, so the $j=3$ torus gives $4/13$ directly. At $L_4(7)$ the listed $U_4(2)$ has automorphism group order prime to 7, excluding containment of any of the displayed classical groups. The case $L_4(2)$ was removed already.
* In BW Table 2, read the rows for the linear parent. For $n\ge9$ we have $|\operatorname{Aut}(H_0)|\le8a q^{3n}$. To verify the exponents, the possible socles are $L_d(q^2)$ with $n=d^2$, $L_d(q)$ with $n=\binom d2,\binom{d+1}2$ or $\binom d3$ (respectively $d\ge5,d\ge3,d=7,8$), even orthogonal groups with $d=10,14$ and $n=2^{d/2-1}$, and $E_6(q)$ with $n=27$. The exponents $2d^2,d^2,d(d-1)/2,78$ in the corresponding elementary order bounds are at most $3n$. The diagonal part is included by taking the adjoint orders, and field and graph factors cost at most $8a$. Thus $32azq^{3n}<q^{n(n-1)/2}$, already true at $n=9$ since $a\le q$ and $z<q$. The only smaller linear row in Table 2 is $n=6$, socle $L_3(q)$ in odd characteristic, with automorphism group order at most $2a q^9$, which also suffices.

We can now count. For $n$ outside $4,5,6,10,14$ use the odd qualifying sum. At $n=4$ use $j=3$ except for $q=4$ (and the removed $q=2$). At $n=5,6$ use $j=5$ and add $j=4$ when $q\ge4$. At $n=5,\ q=3$ use $j=3,5$. At $n=10$ add $j=8$ unless $q=2$. At $n=14$ add $j=14$. In each indicated even supplement $P_j>2j+1$ by GM Lemma 2.1. The numerical checks are in `linear.py`.

### 9.4. Small supplements

The remaining cases here are the other geometric and almost simple groups of §9.3, plus the indicated subfield exception. For the almost simple groups the size alternatives and labels below are from BW as above. A useful observation is that a cyclic subgroup of an almost simple group has trivial core, since every nontrivial normal subgroup contains the nonabelian socle. Thus its coset action is faithful.

* **$(4,4)$.** The $j=4$ primitive prime 17 is absent for the remaining geometric groups by their orders, including the subfield group (the determinant-one scalars multiplying $\mathrm{GL}_4(2)$ must be trivial). In case $\mathcal S$ there is no large row, so $|H|<256$. To exclude 17 in this case use GM at $j=4$ as well. The only row in that dimension and length is Suzuki, requiring an odd exponent of 2 in $q$. No remaining group has order-63 elements. In the small almost simple case their index would be at most 4, impossible. The decomposition groups lack 7, and an element in $\mathrm{GL}_4(2)$ of order divisible by 7 needs a degree-three constituent, leaving only one dimension and no factor 3. Class $\mathcal C_6$ cannot occur in characteristic 2 and dimension 4. Thus a 4-cycle carrying 17 and a 3-cycle carrying a generator of $\mathbb F_{64}^{\times}$ give $16/(17\cdot4)+\varphi(63)/(63\cdot3)$.
* **$(5,2),(6,2)$.** The $j=5$ prime 31 is absent. At $(5,2)$ the remaining geometric group is monomial and misses 7, with no almost simple possibility of order below 32. At $(6,2)$ every remaining group misses at least one of 5 and 7. Indeed the direct-sum factors have dimensions 1, 2 or 3 with respectively 6, 3 or 2 blocks, and the tensor factors have dimensions 2 and 3. There is no large almost simple row and an order below 64 divisible by 35 would be 35. Add the $j=4$ prime 5 if absent, or the $j=3$ prime 7 if absent, requiring exactly one 3-cycle at $n=6$. These lower bounds are each greater than $0.37$.
* **$(6,3)$.** The $j=5$ primitive part is $121$ and order 121 is excluded by §9.3. No remaining group contains an element of projective order 91. The geometric groups here miss 7. The possible large socles are $M_{12}$ and $L_3(3)$, whose automorphism groups miss 13 and 7 respectively. When $|H|<729$ the cyclic subgroup would have index at most 8, impossible since $13\nmid8!$. The projective long torus is cyclic of order 182. Orders 91 and 182 there give, together with $j=5$, the bound $110/(121\cdot5)+2\varphi(91)/(182\cdot6)=314/1001$.
* **$(10,2)$.** The primes 127 and 73 at lengths 7 and 9 are excluded by §9.3. The remaining geometric groups miss 11. The large almost simple socles $M_{22}$ and $L_5(2)$ have automorphism groups missing 31 and 11 respectively. An almost simple group of order below 1024 cannot have a cyclic subgroup of order 1023. We therefore have at least $126/(127\cdot7)+72/(73\cdot9)+\varphi(1023)/(1023\cdot10)>0.30$.

The calculations give the requested bound for projective special linear groups, subject to the cited classification results.

## 10. Irreducible stabilizers in the unitary groups

The following argument covers **all actions of $\mathrm{PSU}_n(q)$ for $n\ge17$**. The smaller dimensions where this argument falls short are listed below and revisited in §13. Sections 10–11 use GM Theorem 2.2 directly and do not need the BW order theorem. The finite inequalities are in `high_rank.py`.

Let $K$ be the preimage of the stabilizer in $\mathrm{SU}_n(q)$, $q=p^a$. Assume $n\ge4$ and $K$ irreducible over $\mathbb F_{q^2}$. As before it suffices to consider maximal nonsoluble projective stabilizers. For odd $j>n/2$, use the full primitive part
\[
 R_j=\Phi^*_{2aj}(p).
\]
Every prime $\ell$ in this part has orders $2aj,2j,j$ for $p,q,q^2$ respectively, so divides $q^j+1$ and is coprime to $q+1$. It has order $j$ for $-q$ as well. We seek a prime $>2j+1$ or a product of two primes with multiplicity from $R_j$ in the order of the coordinate.

By GM Lemma 2.1, $R_j>2j+1$ except possibly for
\[
 (q,j)=(2,3),(2,5),(2,9),(3,3),(5,3).
\]
Indeed if $a>1$ a single primitive prime suffices, and $2aj=6$ with odd $j\ge3$ requires $a=1$. Exactly as in §9.1, each nonexceptional odd length contributes at least $2/(2j+1)$ including its cycle probability, provided $K$ has no such order. These sums suffice by §9.1 and direct checking below 64, except at the dimensions in the following table.

| Field | Dimensions $n\ge4$ requiring a different argument |
|---|---|
| $q=2$ | $4,5,6,7,8,9,10,11,12,14,15,16$ |
| $q=3,5$ | $4,5,6,10,14$ |
| All other $q$ | $6,10,14$ |

Suppose instead that $K$ contains one of the indicated orders, taking a power as needed. Apply GM in $\mathrm{GL}_n(q^2)$ with exponent $j$. Table 1 has no odd exponent. A proper subfield with parameter $p^d$, $d\mid 2a$, $d<2a$, cannot accommodate even one of the primes, as $2aj/d>n$ and scalars do not help. The special unitary alternative is impossible by the order of $K$. The other full classical groups over $\mathbb F_{q^2}$ in GM cannot preserve the Hermitian form. Here is one way to check this last point.

Each of $\mathrm{SL},\mathrm{Sp},\Omega$ on the natural space over $\mathbb F_{q^2}$ contains $I+tN$ for every $t\in\mathbb F_{q^2}$ with $N$ fixed and nonzero. For $\Omega$ with at least two hyperbolic pairs use $\mathrm{diag}(A,A^{-T})$ on those pairs with $A=I+tE_{12}$, giving a subgroup of the derived group since $\mathrm{SL}_2(q^2)$ is perfect. The same works for the symplectic group. In dimensions 4 and 5 the only additional concern is minus type in dimension 4, where the above argument lacks two pairs. In this case $|\Omega_4^-(q^2)|$ is divisible only by primes from $q(q^8-1)$, so an order test on the subgroup alone would be insufficient for a containment claim. Instead one can use a diagonal split torus on one hyperbolic pair. Its diagonal entries are $t,t^{-1},1,1$ for every square $t\in\mathbb F_{q^2}^\times$ (commute a scaling with the interchange of the pair). In dimension 4 the only fields needed here have $q\ge4$. A generator of the square subgroup has order $>q+1$, hence its trace $t+t^{-1}+2$ lies outside $\mathbb F_q$. For an orthogonal element also preserving a Hermitian form the trace must lie in $\mathbb F_q$, by comparing the traces of the inverse and the two adjoints. Finally, whenever the family $I+tN$ is available, invariance of a nonsingular Hermitian matrix $D$ implies
\[
 tDN+t^q N^{qT}D+t^{q+1} N^{qT}DN=0
\]
for every $t$, where $N^{qT}$ denotes entrywise $q$th powering and transposition. Since $q+1<q^2$, comparison gives $DN=0$, a contradiction.

This leaves an extension field of degree $f>1$ dividing both $n,j$. Choose a prime $b\mid f$, necessarily odd. Passing to the subfield of degree $b$ gives $K\le\mathrm{GL}_{n/b}(q^{2b}).b$. If $b=n$ the group is soluble. We use a multiplicity test for the remaining cases. Whenever a matrix is linear over an extension of prime degree $b$, its characteristic polynomial over the base field is a product of $b$ field conjugates. An irreducible of degree coprime to $b$ stays irreducible over the extension and must occur with multiplicity divisible by $b$.

Take any $n/2<k\le n$ with $b\nmid k$. Here $k\ge4$ since $n\ge6$. Choose a prime $\ell$ with $\operatorname{ord}_\ell(-q)=k$ as follows, using Zsigmondy's theorem.

* For $k$ odd take $\operatorname{ord}_\ell(q)=2k$.
* For $4\mid k$ take $\operatorname{ord}_\ell(q)=k$.
* For $k\equiv2\bmod4$ take $\operatorname{ord}_\ell(q)=k/2$, which is odd and at least 3.

In all cases $\ell\ge k+1>b$, and for odd $k$ it is at least $2k+1$. The order of a $k$-coordinate is divisible by $\ell$ with probability at least $1-1/\ell$, including after determinant conditioning. This gives a full $-q$ orbit of length $k$, still full after raising to $b$. The shorter cycles cannot supply the same eigenvalues. Under $q^2$ the powered orbit gives one or two distinct irreducibles of degree $k/\gcd(k,2)$, each of multiplicity one. This is impossible for a $b$th power in $K$, which is extension-linear. Summing gives at least the second sum in §9.1 for odd $b$ without the omission of 6. Its minimum below 64 is $21/55$. This handles the extension alternative and proves the asserted range.

## 11. Irreducible stabilizers in large symplectic groups

**Range.** Write $\mathrm{PSp}_{2n}(q)$ with $n\ge9$ if $q>2$, or $n\ge19$ if $q=2$. Together with Sections 6–7 the next argument covers all actions in this range.

### 11.1. Negative cycles and extension fields

Take $K$ irreducible, the proper inverse image in $\mathrm{Sp}_{2n}(q)$, and $q=p^a$. For negative cycles of length $j>n/2$ take the primitive part $\Phi^*_{2aj}(p)$, so every prime has order $2j$ for $q$. We seek a divisor qualifying for exponent $2j$ in GM. In our range this primitive part is $>4j+1$ with the possible exceptions $q=2$, $j=9,10$, which we omit. For clarity, when $a=1$ this follows from both short lists of GM Lemma 2.1. When $a\ge2$, each prime is at least $2aj+1$, and equality with $4j+1$ for the whole primitive part would require $a=2$ and $4j$ on the list for part equal to exponent plus one, impossible for $j\ge5$.

If $K$ has none of the qualifying orders from these parts then the even-exponent bound in §9.1 gives
\[
 \delta\ \ge \sum_j \frac1{2j}\left(1-\frac{3}{4j+2}\right).
\]
Here $1/2$ is the cost of prescribing the sign. Below rank 64 the minima in the two ranges are $12384019/42325920$ and $49783416551333/169616871652800$ respectively. Thereafter use $(\log 2-1/n)(1-3/(2n))/2$.

Otherwise apply GM with dimension $2n$ and exponent $2j$. The table is empty in these dimensions, and a proper subfield is again impossible by the order for $p$. Among the full classical groups in GM, the symplectic one is excluded by properness. The natural special linear and unitary groups preserve no nonzero bilinear form here. For example in the linear case this follows from elementary matrices, and in the unitary case use determinant-one diagonal matrices in an orthonormal basis, with entries in $\mu_{\sqrt q+1}$. Vary one entry together with an inverse entry away from any prescribed pair to force all coefficients to vanish, including diagonal ones since $\sqrt q+1>2$. The natural orthogonal group $\Omega$ is absolutely irreducible here, so the bilinear form it preserves is unique up to scalar. In odd characteristic that form is symmetric and nonalternating. In even characteristic we treat this possibility in §11.2.

It remains in this subsection to treat an extension field of prime degree $b\mid 2n$, as in §10. For odd $b$ use both signs of long cycles $j>n/2$ with $b\nmid j$, omitting $j=6$ and also $j=n-1$ when $b=n$. On the positive cycle take a primitive prime of $q^j-1$, and on the negative one take a primitive prime of $q^{2j}-1$. These primes exceed $b$. Indeed if $b=n$, the only possible equality for a positive cycle would require $j=n-1$. For $b=3$ discard the positive cycles with $j\le2n/3$. Now each exponent is coprime to $b$ and exceeds $2n/b$, so its prime cannot divide $|\mathrm{GL}_{2n/b}(q^b).b|$. The combined contribution from a length with both signs is at least $2/(2j+1)$ for odd $j$, and $1/(j+1)$ for even $j$. Take half this bound when using only the negative sign. The minimum below rank 256 is $6833/22770$. For $b\ge5$ use the estimate of §9.1 with an additional loss of at most $1/(n-1)$. For $b=3$ the omitted positive terms cost at most $1/6+1/(2n)$, by counting at most $n/6+1/2$ lengths each with weight at most $1/n$. Thus for $n\ge256$ we still have at least $(2/3)\log2-1/6-9/(2n)>89/325$.

**Quadratic extension.** The square of any element of $K$ is $\mathbb F_{q^2}$-linear. As in §9.2 this forbids any odd-degree irreducible of odd multiplicity in the square. For odd $j\ge3$ select a positive $j$-cycle carrying a primitive prime of $q^j-1$ in its coordinate order and require no other positive cycle of length divisible by $j$. The order of $q$ modulo the prime is odd, so negative cycles cannot share it, and the two reciprocal orbits from this cycle are distinct, also after squaring. Thus we obtain a forbidden multiplicity one.

For $9\le n<128$, apply the first two Bonferroni terms to these events. A lower bound is
\[
 \sum_{\substack{3\le j\le n\\j\ {\rm odd}}}
 \frac1{2j+1}\prod_{r=1}^{\lfloor n/j\rfloor-1}\left(1-\frac1{2jr}\right)
 -\sum_{\substack{3\le i<j,\ i,j\ {\rm odd}\\i+j\le n,\ i\nmid j}}\frac1{4ij}.
\]
The product is the probability of no positive multiple of $j$ in the residual signed permutation, by extracting the coefficient of $u^{n-j}$ in $(1-u^j)^{1/(2j)}/(1-u)$. Two marked positive cycles give the second sum. The minimum is $21193/75240$ at $n=10$.

For $n\ge128$ retain just the odd $n/6<j\le n$, and set $S=\sum 1/(2j)$ over these lengths. The integral bound for the harmonic series and the alternating-series bound give $|S-(\log 6)/4|\le3/n$. Thus
\[
 L=1.79/4-3/128\le S\le 1.80/4+3/128.
\]
The losses from the primitive prime and other positive multiples are together at most $(1/2+H_5)/j$ relative to each weight. The second sum is at most $S^2/2$. With $c=1-(1/2+H_5)6/128$, we have $S<c$, so $cS-S^2/2\ge cL-L^2/2=356891/1280000>89/325$.

### 11.2. Orthogonal subgroups in even characteristic

Write $B$ for the alternating form. If $K$ contains a natural $\Omega_{2n}^\pm(q)$, scale its defining quadratic form $Q$ so its polar form is $B$. First we show that $K$ must preserve $Q$. We use the standard facts from Witt's lemma and the Dickson invariant that $O(Q)$ is transitive on nonzero vectors of any given $Q$-value and $\Omega(Q)$ has index two, with a symmetry in a nonsingular vector outside $\Omega(Q)$. Such a symmetry can be chosen in the perpendicular space to any given vector, so $\Omega(Q)$ has the same transitivity.

All quadratic forms with this polar form are $Q_v(x)=Q(x)+B(x,v)^2$ for unique vectors $v$. With $\operatorname{Tr}$ the absolute trace, define the sign by the sum of $(-1)^{\operatorname{Tr}Q(x)}$ over $x$, divided by $q^n$. Its value is $\pm1$ by squaring the sum and using nondegeneracy. It multiplies under orthogonal sums, and translation by $v$ gives
\[
 \operatorname{sign}(Q_v)=\operatorname{sign}(Q)(-1)^{\operatorname{Tr}Q(v)}.
\]
These are the usual two types of quadratic forms.

If $K$ moves $Q$ to $Q_v$ with $v\ne0$, put $d=Q(v)$. Its orbit then includes all $Q_w$ with $w\ne0,\ Q(w)=d$. At each form $P$ in this orbit the same statement holds with $P$ in place of $Q$, by conjugation. Any $Q_u$ of the same sign with $u\ne0$ can be reached in at most two steps. Choose $z$ with $z^2+z=Q(u)$, possible since $\operatorname{Tr}Q(u)=0$. Choose $w\ne0,u$ with $B(u,w)=z$ and $Q(w)=d$. To see existence, split off a nonsingular plane containing $u$, prescribe the component there to meet the linear constraint, and use a hyperbolic pair in the complement to obtain the required value with nonzero complementary component. Then $Q_w(u+w)=d$ and $(Q_w)_{u+w}=Q_u$. Thus $K$ would have the entire symplectic orbit, with point stabilizer containing $\Omega(Q)$, giving index at most two in the simple symplectic group. This contradicts properness.

We now count elements preserving forms of only the opposite sign. When 1 is not an eigenvalue, there is a unique invariant form with polar form $B$, since the affine action on the forms has invertible linear part minus identity. Its sign depends only on the semisimple part. Indeed that part also has no eigenvalue 1, and its unique invariant form is preserved by the commuting unipotent part. On a signed torus the sign is the product of cycle signs. Positive factors preserve the split form on a space and its dual. Negative factors on $\mathbb F_{q^{2j}}$ preserve $\operatorname{Tr}_{q^j/q}(x^{q^j+1})$, of negative sign by summing the additive character over the norm fibres (each nonzero fibre has size $q^j+1$).

Let $A_m$ be the mass in rank $m$ with no eigenvalue 1 and $B_m$ the difference of the positive and negative sign masses on that event. As in §7, the torus formula gives
\[
 \sum A_m u^m=\frac1{1-u}\prod_{i\ge1}(1-u/q^{2i-1}),\qquad
 \sum B_m u^m=\prod_{i\ge1}(1-u/q^{2i}).
\]
In fact the respective cycle multipliers are $1-q^j/(q^{2j}-1)$ and $-1/(q^{2j}-1)$. Thus for $m\ge4$, $|B_m|\le1/(3^4\,4!)$ by the elementary symmetric function bound. When $q\ge4$, $A_m\ge1-q/(q^2-1)\ge11/15$, so either sign alone suffices.

At $q=2$ the cubic truncation as in §5 gives $A_m\ge A_3>419/1000$ for $m\ge3$. Use also a single unipotent Jordan block of size 4 or 6 as the entire 1-primary space, together with a complement having no eigenvalue 1. In rank $h=2,3$ the block has mass $2^{-h}$ by §7.1. It admits invariant forms of only one sign. To verify existence for a block $g$, start with any refinement $P$ of the polar form. The linear functional $P(gx)+P(x)$ over $\mathbb F_2$ vanishes on $\ker(g-I)$, hence factors through $g-I$. Adding the resulting linear functional to $P$ gives an invariant refinement. For nonzero fixed vector $w$, write $w=(g-I)y$ with $y\in\operatorname{im}(g-I)$, possible by the block length. Then $B(y,w)=0$ and invariance gives $P_{\rm inv}(w)=0$. The invariant refinements differ by the fixed vector $w$, so have the same sign. Regardless of the block sign, count the required sign on the complement. By the unique primary decomposition the three disjoint events give at least
\[
 \frac{1+1/4+1/8}{2}\left(A_3-\frac{1}{3^4\,4!}\right)
 =\frac{313511}{1088640}>\frac{89}{325}.
\]
This completes the symplectic argument in the stated range.

## 12. Orthogonal groups of large rank

Let $D=2n$ or $2n+1$, $n\ge20$. We treat both reducible and irreducible stabilizers in $\mathrm P\Omega_D^{(\pm)}(q)$. In odd dimension take $q$ odd, since the even-field case gives a symplectic group. The rank cutoff is a convenient sufficient value. The inequalities are checked in `orthogonal.py`.

### 12.1. A comparison of torus distributions

Work upstairs in $\Omega$. In $\mathrm{SO}$ use the signed permutation model of §4, with one extra eigenvalue 1 in odd dimension. In even dimension condition the product of the signs on the prescribed type. This follows by taking the Weyl group of type $D_n$ or its twisted coset in type $B_n$, as in [Niemeyer, Popiel and Praeger, §2.2](https://arxiv.org/pdf/1205.1454#page=8). A split Weyl class, when present, gives identical spectral statistics on both pieces. In characteristic two $\mathrm{SO}$ here denotes the connected orthogonal group on rational points, equal to $\Omega$.

For odd $q$ impose also trivial spinor norm. This is a semisimple test because unipotents have odd order. The spinor character is nontrivial on **each** cyclic factor. Here are details using [the Zassenhaus formula, discussed by Conrad on p. 351](https://math.stanford.edu/~conrad/papers/luminysga3smf.pdf#page=351), which gives $\det((1+g)/2)$ modulo squares in the absence of eigenvalue $-1$.

* For a positive cycle with generator $x\in\mathbb F_{q^j}^\times$, the determinant has the square class of the norm of $x$, by multiplying $1+x$ and $1+x^{-1}$. The exceptional generator $x=-1$ for $q=3,j=1$ acts as minus identity on a hyperbolic plane, whose discriminant is nonsquare there.
* For a negative cycle take $x$ of order $q^j+1$. The determinant has square class the norm from $\mathbb F_{q^{2j}}$ of $1+x$. This is nonsquare since
\[
 (1+x)^{(q^{2j}-1)/2}=x^{-(q^j+1)/2}=-1 .
\]

Consequently the underlying permutation stays uniform. Conditional on it, all cycles except a marked one may be sampled exactly as in the symplectic model. On the marked cycle choose the sign to enforce the type if required, and sample its coordinate to enforce the spinor norm if required. Relative to an unconditioned marked cycle, event probabilities increase by a factor of at most 2 in even characteristic and 4 in odd characteristic. In particular, prescriptions involving only odd-order components of a coordinate are unaffected by the spinor constraint.

Mark a **longest** cycle, breaking ties by the least letter, and use the same other cycles in the two models. If the new coordinate gives a full rank part $j$, any attainable sum in the new model was also attainable in the old one, since the old parts on that cycle sum to $j$. To gain a new attainable $k$ it is necessary to split into parts of size at most $k$. The following computation bounds the probability of that change.

Let $M$ be the longest cycle length and put
\[
 s_j(q,k)=\sum_{d\mid j,\ d<j,\ d\le k}\frac{q^d}{q^j-1}.
\]
This bounds the relevant unconditioned splitting probability by §6. Use an upper envelope $a_j(k)$ equal to $16/2^{22}$ for $j\ge44$, and recursively for $j=43,\ldots,1$ take
\[
 a_j(k)=\min\{1,\max(\mathbf1_{j=1},2s_j(2,k),4s_j(3,k),a_{j+1}(k))\}.
\]
The tail follows from §6. The marked singleton is counted in full so that $k=1$ also bounds the decrease in avoidance probability of either or both of $1,-1$ in the paired spectrum. The expected error is bounded above by
\[
 E(n,k)=a_{44}(k)+\sum_{j=1}^{43}(a_j(k)-a_{j+1}(k))\Pr(M\le j).
\]
Here $P(n,j)=\Pr(M\le j)$ is computed by $P(0,j)=1$, $nP(n,j)=\sum_{i=1}^{\min(n,j)}P(n-i,j)$, marking the cycle through a specified letter. It decreases weakly with $n$ by deleting a letter of a uniform permutation from its cycle. Thus $E(n,1)<0.009$ for $n\ge19$ and $E(n,k)<0.011$ for every $k$ when $n\ge32$, by the calculations at 19 and 32. The envelope is independent of $k$ for $k\ge44$.

### 12.2. Subspaces

First strengthen the symplectic interior estimate of §6 to $C=5/7$. In that induction replace $e_j$ by the smaller upper bound $\sum_{d\mid j,\ d\le k}2^d/(2^j-1)$ from the exact formula for $B_{j,d}$. The checking script gives a maximum below $0.713823$ for $4\le n<64$ with no exceptions. In the tail argument the two losses are below $0.256823$ and $0.253946$ respectively, against slacks $2/7$ and $5/7$. Hence every interior missing-sum probability in the orthogonal model for $n\ge32$ is at least $2/7-0.011>89/325$.

For $20\le n<32$ apply the same induction recursively, retaining the residual bound instead of replacing it by $C$. Write $u(m,k)=0$ for $m<k$, complement $k$ to $\min(k,m-k)$ otherwise, and use 1 at $k=0,1$. In the interior the bound is
\[
 u(n,k)=\frac1n\left(k+\sum_{j=k+1}^n
 \min\{1,u(n-j,k)+(1-u(n-j,k))s_j(2,k)\}\right).
\]
The maximum of $u(n,k)+E(n,k)$ for $2\le k\le n/2$ in these ranks is below $0.717804$, attained as an upper estimate at $(20,2)$.

The necessary subset tests are as follows.

* For a nondegenerate invariant $2k$-space one needs attainability of $k$. In odd characteristic the multiplicities at $1,-1$ in the subspace may both be odd. The total number of rank-one parts available at these two eigenvalues is $\lfloor m_+/2\rfloor+\lfloor m_-/2\rfloor$ for ambient multiplicities $m_\pm$. The number needed is at most this, since at most one ambient multiplicity is odd and the number of selected eigenvalues from the two combined is even. Away from these eigenvalues use reciprocal pairing as in §4. In even characteristic use the alternating polar form directly.
* A totally singular $k$-space requires attainability of $n-k$, equivalently $k$, by applying the same pairing argument to the middle quotient. In odd dimension the middle quotient has odd dimension, and removal of the subspace and its dual takes even multiplicities at both $1,-1$. For $k=n-1,n$ a negative $n/2<j<n$ cycle with a primitive prime of $q^{2j}-1$ excludes the subspace, just as in §7.3. The middle quotient has dimension at most 3. The contributing mass is at least $(\log 2-2/n)(1-1/(n+1))/2$ for $n\ge512$. For $20\le n<512$ it dominates the negative-cycle estimate checked in §12.3.
* In odd characteristic a degenerate subspace gives a totally singular radical. In even characteristic take the zero set of the quadratic form on the polar radical. This is an invariant subspace since the restriction is the square of a linear functional. If the radical is nonzero and this zero set is trivial then the radical is a nonsingular invariant line. In odd ambient dimension take the perpendicular complement of a nondegenerate odd-dimensional subspace. In even dimension and odd characteristic any invariant nondegenerate odd-dimensional subspace forces an eigenvalue $1$ or $-1$.

For the endpoints, when $q\ge3$ the unconditioned symplectic probability of no rank-one part exceeds $0.293$ for ranks at least 19. For the seven small fields use (2) through rank 48 and its error bound thereafter, restricting this assertion to $q\ge3$. For $q\ge11$ use the same estimate as §7.1 with the sharper lower bound $11/30$ for the ordinary permutation derangement probability in degrees at least 4. Thus after a loss of $0.009$ we still exclude all subspaces requiring rank 1 or $n-1$, as well as odd-dimensional nondegenerate spaces in even dimension.

For $q=2$, absence of eigenvalue 1 has probability at least $1/3-0.009$ by §7.1. This covers every invariant line and the split plane, since its isometry group has order 2. For a nonsplit plane we already have at least $0.238-0.009$ from no rank-one part, by (2). Add the case where the 1-primary space is a split plane acted on trivially, with no rank-one part in the complement. An invariant nonsplit plane cannot mix the primary spaces, since a 1-eigenvalue on an isometry of a binary plane forces both eigenvalues to be 1. Counting decompositions under the full orthogonal group, the added mass is at least $(0.238-0.009)/2$. Indeed the plane group has order 2, and the complement must be in its index-two connected group, just as the ambient element must. The primary space is unique. The combined bound suffices. For rank $n-1$ of a nondegenerate subspace take its perpendicular plane.

The remaining case is a **nonsingular line in odd dimension**. There are two possible square classes of line. Count elements whose entire 1-primary component is a line of the other class, and whose even-dimensional complement has no eigenvalues $\pm1$. For each prescribed class the probability is half the latter avoidance probability in the corresponding even-dimensional $\Omega$. Indeed in $\mathrm{SO}_{2n+1}$ the line stabilizer has order $|O_{2n}|$. For identity on the line and trivial spinor norm the complement lies in $\Omega_{2n}$ of order $|O_{2n}|/4$, and passing from the ambient $\mathrm{SO}$ to $\Omega$ doubles the proportion. The primary component is again unique.

In the unrestricted signed model the series for avoiding $\pm1$ is $(1-u)^{-1}\prod_{i\ge1}(1-u/q^{2i-1})^2$, by excluding both coordinates in each cyclic factor. For $q\ge5$ the linear truncation gives $1-2q/(q^2-1)\ge7/12$, sufficient after subtracting $0.009$ and halving. At $q=3$ the cubic truncation gives $23767/58240$. Add the disjoint event that the 1-primary space is a single unipotent block of size 3 on a nondegenerate summand of either type, with the same avoidance on the complement. The only eigenline in that block is singular by the image argument of §7.1. In $\mathrm{SO}_3(q)\simeq\mathrm{PGL}_2(q)$ the nonidentity unipotents have mass $1/q$, all have trivial spinor norm, and each is a single block (a nonidentity unipotent isometry cannot have a fixed hyperplane in odd characteristic, by the reflection description or by expanding the form). Counting the two possible decompositions gives the same factor $1/2$ for each type times $1/q$. In detail the stabilizer in $\mathrm{SO}$ has order $|\mathrm{SO}_3|\,|O_{2n-2}|$ and the same complement and ambient index factors apply as for a line. Thus the combined lower bound is
\[
 (1/2+1/3)\left(23767/58240-0.009\right)>89/325 .
\]
This accounts for every reducible subgroup.

### 12.3. Irreducible subgroups

Apply §11.1 to the inverse image $K$ in $\Omega_D$, with $n/2<j<n$ and exponent $2j>D/2$. Sign conditioning does not affect one prescribed cycle of length $j<n$, and the spinor condition does not affect its primitive part. If all qualifying orders are absent the negative-cycle bound is
\[
 \sum_{n/2<j<n}\frac{1-3/(4j+2)}{2j}.
\]
This is at least $(\log 2-2/n)(1-3/(2n))/2$ for $n\ge512$, and is checked directly for smaller $n\ge20$. Since $j\ge11$, there are no primitive-part exceptions. Otherwise GM again excludes subfields and has no exceptional row. The full linear and unitary alternatives are excluded by invariant forms as in §11. In odd characteristic the full symplectic group cannot preserve a nondegenerate symmetric form by uniqueness of its alternating form. In even characteristic it is larger than $\Omega_D$. A natural $\Omega_D$ contained in $K$ would preserve the same form up to scaling, by absolute irreducibility. In characteristic two the polar form is determined up to scalar and two refinements with the same polar form differ by a squared linear functional, necessarily zero by irreducibility. Thus containment would force the whole group.

It remains to exclude extension fields of prime degree $b\mid D$. If $b=D$ use solubility. For odd $b<D$ use both signs with $n/2<j<n$, $b\nmid j$, omitting $j=b-1$ and dropping the positive sign for $b=3$ when $j\le D/3$. Indeed $b\le n$ and $b$ can be a primitive prime at such a positive length only if $j=b-1$. The order exclusions of §11.1 now apply since $j>D/b$ on every retained positive term, and $2j>D/b$ on every negative term. The multiples of $b$ cost at most $(\log 2)/b+2/n$, by keeping the first summand and integrating the rest. From $\log2-2/n$ subtract this, $2/n$ for reducing weights, at most $2/n$ for the length $b-1$, and at most $1/6+1/n$ for the positive signs omitted at $b=3$ (there are at most $n/6+1$ such lengths). Thus for $n\ge512$ the bound is at least $(2/3)\log2-1/6-9/n>89/325$. Below 512 use the retained weights from §11.1 with these omissions for each $D,b$. The minimum is $119141/417690$ at $D=45,b=3$.

For $b=2$ the dimension is even. When $n\ge512$ use the positive odd cycles in §11.1 with $n/6<j<n$. For the residual permutation forbid **all** other cycles of lengths divisible by $j$, of either sign, at relative cost at most $H_5/j$ by the union bound. The residual ordinary permutation stays uniform. The two-cycle intersection bound doubles only at $i+j=n$ because of sign conditioning. Its extra cost is at most $3S/n$ since $1/(2j)<3/n$ on this interval and $S$ is the sum of the $1/(2i)$ weights. Consequently $cS-S^2/2$ is still valid with
\[
 c=1-(1/2+H_5)6/n-3/n,\qquad
 1.79/4-4/n\le S\le1.80/4+3/n .
\]
This exceeds the target already at $n=512$, using the same monotonicity as in §11.1. In the finite range use odd lengths $n/6<j<n$, replacing $n/6$ by $n/5$ for $20\le n\le22$. The same argument with actual sums gives the lower bound
\[
 \sum_j\frac{1-H_{\lfloor n/j\rfloor-1}/j}{2j+1}
 -\sum_{\substack{i<j,\ i+j\le n\\i\nmid j}}\frac{1+\mathbf1_{i+j=n}}{4ij},
\]
where the second sum uses two of the selected lengths and $H_0=0$. Its minimum on $20\le n<512$ is $1060465489/3661347690$ at $n=20$. This completes the stated large-rank argument.

## 13. The remaining unitary dimensions

Consider the exceptions in §10. This part uses the standard geometric subgroup descriptions in Aschbacher's theorem (see §9 and Kleidman–Liebeck, *The Subgroup Structure of the Finite Classical Groups*, Chapter 4) and [BW, Theorem 1 and Tables 1–2](https://arxiv.org/pdf/2611.15410#page=2). For the list of structures and field conditions see [Appendix A](Classical.md). The additional calculations are in `unitary.py`. Put $z=(n,q+1)$ and $M=|K|=z|H|$, retaining the notation of §10.

**Four table cases.** In the library the maximal labels at $U_4(2),U_5(2),U_6(2)$ have no repetitions, the scan covers each of them and the minima are $31/80,1168/2673,67559/168960$ respectively. At [the group $U_4(3)$](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/U4%283%29.html) the 12 distinct maximal labels give minimum $9559/23328$. The four repeated labels are `L3(4)`, `A7`, `U4(3)M12` and `A6.2_3`. The two middle labels each account for two copies of $A_7$. The subgroups of type $A_6.2$ miss 7 and hence the nonidentity elements in the projective 3-cycle torus, giving $2/7$. All the $A_7,L_3(4)$ copies miss orders 8, 9 and 12. In $A_7$ this follows from cycle shapes and parity. In $L_3(4)$ the projective semisimple torus orders are 3, 5 and 7, the unipotent exponent is 4 and a unipotent part of order 4 forces scalar semisimple part by the single Jordan block. In $U_4(3)$ the classes 15 through 20 have orders $8,9,9,9,9,12$ by the power maps and centralizers $8,27,27,27,27,12$. Their total mass is $1/8+4/27+1/12>89/325$. This covers the repetitions.

### 13.1. Geometric groups

The cases left at this point are $n=4,q=5$, $n=5,q=3,5$, the dimensions $6,10,14$ with $q\ge3$, and the outstanding binary dimensions between 7 and 16. Use the following tests.

1. At every odd $j>n/2$ in these cases there exists a prime of order $2j$ for $q$, hence order $j$ for $-q$. It exceeds $n$. The prime contributes at least $2/(2j+1)$ if absent. By §9.1 these lengths alone suffice except at $6,10,14$ (include $j=3$ at $4,5$). At these three even dimensions one may add either the boundary $j=n/2$ with **exactly one** such cycle, of mass at least $(1-1/j)2/(2j+1)$, or the length $j=n-2$ with a primitive prime of $q^j-1$, of mass at least $1/(j+1)$. These even lengths are divisible by four, so the prime has order $j$ also for $-q$. The cycle events used together are disjoint.
2. In an extension of odd prime degree use §10. In degree two every square is extension-linear. The odd cycles in test 1 (including the boundary) force an odd-degree irreducible of multiplicity one in the square. The same test works for a subgroup preserving a nondegenerate bilinear form up to scalars by §9.2, now over $\mathbb F_{q^2}$. The selected odd orbit is a single irreducible over this field. Its transform under the bilinear involution cannot be a different orbit from the shorter cycles. This deals also with the fully deleted module alternative of BW.
3. In a proper subfield up to scalars take a prime degree $b$ of reduction from $\mathbb F_{q^2}$. For $b$ odd use the primes of order $2aj$ for $p$ instead, with the same odd lengths. The order over the subfield is $bj>n$, even for the boundary. For $b=2$ the matrices are scalar multiples of matrices over $\mathbb F_q$, so the Hermitian form matrix supplies a nondegenerate bilinear form preserved up to scalars. Indeed entrywise $q$-powering changes such a matrix just by a scalar.
4. In the decomposition and tensor classes with nondegenerate unitary factors, the linear factors have unitary dimensions at most $n/2$ and the permutation factor degree is at most $n$. Hence the odd primes in test 1 for $j>n/2$ are absent by the unitary order formula. At $n=6,10,14$ the boundary prime exceeds $n$ too, and only a factor of dimension $n/2$ can supply it. If such a factor occurs, use the even supplement instead. The permutation factor then has degree at most two and the unitary factors have dimensions at most $n/2<n-2$. For a pair of complementary totally isotropic spaces interchanged by the group, the square preserves each. Its characteristic polynomial is the product for one space and its conjugate dual. The odd irreducible from test 1 in the square is self-conjugate-dual and occurs just once, which is impossible.
5. In the symplectic-type class the dimension is $r^c$ with $r$ prime dividing $q+1$. This leaves $n=4,q=5$ or $n=9,q=2$. In the first case the scalar, extraspecial and $\mathrm{Sp}_4(2)$ factors miss 7, giving $2/7$. In the second case the corresponding factors, using $\mathrm{Sp}_4(3)$, miss 11 and 43 at lengths 5 and 7, giving at least $2/11+2/15$.

Together with the reducible case this leaves the almost simple subgroups in BW.

### 13.2. Small almost simple subgroups

First suppose $|H|<q^n$. For $q=2$ the following order enumeration is convenient, and independent of any fusion data. If the semisimple order divides $M$, every coordinate must have order dividing $M$. For a cycle of length $j$ this restricts its coordinate to a subgroup of size $s_j=(M,Q_j)$. For a determinant character of order $e$, its average on this subgroup is 1 if $e\mid Q_j/s_j$ and zero otherwise. Therefore the proportion in $\mathrm{SU}_n(q)$ with semisimple order **not** dividing $M$ is exactly
\[
 1-\sum_{e\mid q+1}\varphi(e)[u^n]\exp\left(
 \sum_{j=1}^n\frac{u^j}{j}\frac{s_j}{Q_j}\mathbf 1_{e\mid Q_j/s_j}\right).
\]
Only the gcd of $M$ with $\operatorname{lcm}(Q_1,\ldots,Q_n)$ matters. The script starts with $z$ and successively takes least common multiples with every divisor of each $Q_j$, discarding values $\ge zq^n$. The relevant gcd is among the results, since it is the lcm of the $s_j$ and contains $z$. It suffices to test divisibility-maximal results. The weakest bound for $7\le n\le16$ is $1537/3311$, at $n=7$ with effective order 45.

Now take $q\ge3$ and $n=5,6,10,14$. By §10 we may assume the qualifying orders at the long odd lengths $j\ge5$ are absent, since their presence would force the already treated extension case. Thus we have the base sum of $2/(2j+1)$ at odd $j\ge5$ above $n/2$. We supplement it using $M<zq^n$. If $j<n$ and $Q_j\nmid M$, at least half the $j$-cycle coordinates have order not dividing $M$. At $j=n/2$ take exactly one such cycle. The following supplementary events are disjoint from the base event.

* At $n=5$ we need only $q=3,5$, so $z=1$. Since $\operatorname{lcm}(Q_3,Q_4)=(q^2-q+1)(q^4-1)>q^5$, we gain at least $1/8$.
* At $n=6$ add to this lcm the primitive part of $q^3-1$, namely $(q^2+q+1)/\gcd(3,q-1)$. It is coprime to the preceding lcm. The product is at least $(q^4+q^2+1)(q^4-1)/3>6q^6$ for $q\ge5$ and exceeds $zq^6$ also at $q=3,4$. Thus one of the three tests must fail divisibility. The masses available are at least $1/9,1/8,1/7$ respectively, the last from the 6-cycle since the primitive part is coprime to the determinant group and every prime therein is at least 7.
* At $n=10,14$ put $m=n/2$. The lcm of $Q_m,Q_{n-2}$ is their product divided by $q+1$, since $\gcd(2m,n-2)=2$ and $m$ is odd. It exceeds $(q+1)q^n$ for $q\ge3$ (already $(q^m+1)(1-q^{2-n})>q^2(q+1)^2$ at $m=5$). Either supplement suffices, with weights at least $(1-1/m)/(2m)$ and $1/(2(n-2))$.

At $n=4,q=5$, if 7 is absent use the 3-cycle. Otherwise 13 is absent. Indeed a nonsoluble almost simple order below 625 divisible by 91 would be $91t$ with $1\le t\le6$. The nontrivial Sylow counts would have to divide $7t,13t$ and be 1 modulo 13 and 7 respectively. The only simultaneous possibility is $t=6$ with counts 14 and 78, giving too many elements. Also an element of order 63 would give a faithful permutation representation of degree at most 9 on the cosets of its cyclic subgroup. No permutation on nine letters has order 63. Thus we may count the 4-cycle with prime 13 and the 3-cycle with coordinate order divisible by 63 in $\mu_{126}$. The projective quotient cannot kill these odd divisors. This gives $3/13+4/21$.

### 13.3. Tabulated almost simple subgroups

For $q=2$ the remaining BW entries at the required dimensions have the following socles. The script evaluates the formula of §13.2 with $M$ replaced by $z$ times an upper multiple of the automorphism group order. It uses the table order of the socle multiplied by the indicated outer factor.

| $n$ | Socles | Outer factors used |
|---|---|---|
| 9 | $L_2(19),J_3,L_3(4)$ | $2,2,12$ |
| 10 | $U_5(2)$ | $2$ |
| 12 | Suz | $2$ |
| 15 | $U_6(2)$ | $6$ |
| 16 | $A_{11},L_4(4),\mathrm P\Omega_{10}^-(2)$ | $2,4,2$ |

The lowest resulting bound exceeds $0.464$. Dimension 13 already satisfies §10. The $A_{11}$ entry belongs to dimension 16 by BW Table 1. The first row of Table 2 also gives $L_4(4)$ there by Remark 1(f). The two automorphism orders are $11!$ and $4|\mathrm{SL}_4(4)|$. Both divide $2|\Omega^-_{10}(2)|=50030759116800$ with respective quotients $1253376$ and $12672$. Thus the last order multiple alone suffices in dimension 16. The script checks all three. Dimension 11 needs no tabulated row.

For the remaining fields use the following entries of BW Tables 1–2.

* At $(4,5)$ the possibilities $A_7,U_4(2)$ have automorphism groups missing respectively both orders 13 and 63, or the prime 7. Use §13.2. At $(5,5)$ the $U_4(2)$ case misses both 7 and 521 at lengths 3 and 5. There is no large row needed at $(5,3)$.
* At $n=6$ the cross-characteristic rows needed are $U_4(3)$ for $q=5,11$ and $L_3(4)$ for $q=5$. Their automorphism groups miss the primes of order 10 for $q$ and the primitive prime 13 or 61 for $q^4-1$ respectively. At $(10,3)$ the $M_{22}$ row misses the primes of orders 14 and 18 for $q$, and 41 at length 8. At $(14,5)$ even including the row $H_0=\mathrm{PSp}_6(3)$ for an outer extension, the automorphism group misses the primes of orders $18,22,26$ for $q$ and 601 at length 12. In each case use the odd lengths and the even supplement in test 1.
* The defining-characteristic rows for $n=6,10$ are unitary socles $U_d(q)$ with $d=3$ at $n=6$ and $d=4,5$ at $n=10$. Take primitive primes of $p^{2aj}-1$ for the odd lengths $j>n/2$, and of $p^{a(n-2)}-1$ for the even supplement. Their orders for $-q$ exceed $d$, so they are absent even from the full projective unitary group of dimension $d$. They also exceed the field and graph factors of combined order at most $2a$. There is no defining-characteristic row needed at $n=14$.

This completes the unitary case using the stated external inputs.

## 14. Symplectic groups down to rank five

We now finish the range $n\ge5$ left by §11. Here $2n$ is the natural dimension. It suffices to treat $5\le n\le8$ for $q\ge3$ and $5\le n\le18$ for $q=2$. Use Aschbacher's geometric descriptions as in §13 and the same BW tables for $\mathcal S$. The script is `symplectic.py`.

### 14.1. Geometric groups

For each length $n/2<j\le n$ a negative cycle with a primitive prime for $q^{2j}-1$ has weight at least $1/(2j+1)$. The sum suffices throughout this range. The one existence exception is $q=2,j=3$, affecting only rank 5.

* For the decomposition and tensor cases the linear factors have dimensions at most $n$, and the permutation factor has degree at most $n$. In the direct sum case the blocks have even dimension, or there are two complementary Lagrangians. None of the primitive primes, which exceed $n$, can occur. At $n=5,q=2$ use the negative lengths 4 and 5, and in the five-block case also the positive length 5 with prime 31. For the Lagrangian pair or tensor factors of dimensions 2 and 5, use a negative 3-cycle of coordinate order 9 instead, adding $(2/3)/6$. Indeed 2 has order 6 modulo 9, so none of the linear factors have elements of order 9, nor does an extension of their product by a group of order two.
* In a subfield group take primitive primes for $p^{2aj}-1$, which are absent because the subfield degree of each prime is at least $4j>2n$. The symplectic-type class requires $2n$ a power of two and $q$ odd, so only $n=8$ occurs here. Its extraspecial normalizer has no qualifying divisor for exponent $2j$ with $j=5,6,7,8$. Apart from scalars and 2-powers its order divides $|\mathrm{Sp}_8(2)|$, whose only prime above 7 is 17, occurring once. Thus use the qualifying bound of §11.1, which suffices at 8. In the orthogonal case in even characteristic use §11.2. For $q=2$ and $n=5,6$ note that $A_2\ge A_3$ and allow the slightly larger bias $1/(3^3\,3!)$ on residual ranks at least 3 and $1/(3^2\,2!)$ on residual rank 2. In particular the bound
\[
 \tfrac12\big((1+1/4)(0.419-1/162)+(1/8)(0.419-1/18)\big)
\]
still suffices.
* For odd prime extension degree $b\mid n$, at $q=2$ the order test of §14.2 works even for $b|\mathrm{GL}_{2n/b}(2^b)|$ in the finite range. For $q\ge3$, the pairs $(n,b)$ are $(5,5),(6,3),(7,7)$. At ranks 5 and 7 use both signs at $j=3$ and $j=4,5$, respectively, with primitive primes of degrees $j$ and $2j$. At rank 6 use both signs at 5 and the negative sign at 4. The primes are different from $b$ (check the selected degrees against $b-1$), their degrees are coprime to $b$ and exceed $2n/b$, so they are absent. This gives at least $2/7$, $1/9+2/11$, $1/5+2/11$ at ranks $5,6,7$ respectively.
* For quadratic extensions the classical possibilities are the unitary type $\mathrm U_n(q).2$ and, for $n$ even, $\mathrm{Sp}_n(q^2).2$ on the restricted module. For the unitary type use positive odd and negative even $j>n/2$. Primitive primes of respective degrees $j,2j$ have order $2j$ for $-q$ and do not divide the unitary order. Each length contributes at least $1/(2j+1)$. For $\mathrm{Sp}_n(q^2).2$, ranks at least 9 are already handled by the quadratic extension argument in §11.1. For $n=6,8$ use **both** signs at odd $j>n/2$ and at $j=3=n/2$ for $n=6$ with exactly one cycle of that length. Take primitive primes of degrees $j,2j$ respectively, replacing the missing negative primitive prime at $(q,j)=(2,3)$ by coordinate order 9. The square retains the specified odd divisor. For a positive cycle the two distinct degree-$j$ irreducibles in the square both have multiplicity one, impossible by extension-linearity. For a negative cycle the degree-$2j$ irreducible splits over $\mathbb F_{q^2}$ into two distinct reciprocal degree-$j$ factors because $j$ is odd. The characteristic polynomial over $\mathbb F_q$ of a restricted symplectic matrix is $f f^{(q)}$ for a reciprocal polynomial $f$ over $\mathbb F_{q^2}$. The two factors must have equal multiplicity in $f$ and are interchanged by conjugation, so the original irreducible cannot have multiplicity one. Shorter cycles cannot repeat it. The bounds are at least $(2/9)(2/3)+2/11$ and $2/11+2/15$ respectively.

### 14.2. Almost simple groups

For $\mathcal S$ with $q\ge3$, except $n=5,\ q=3,4,5$, the qualifying-order argument of §11.1 applies directly. There is no GM table entry in dimension at least 10. An extension field is impossible for this class since its perfect residual acts absolutely irreducibly and would centralize the larger field. The other GM alternatives are excluded as in §11. For clarity about the numerical estimates, $\Phi^*_{2aj}(p)>4j+1$ throughout this application, using GM Lemma 2.1. The bound of §11.1 suffices at ranks 5, 7, 8. For rank 6 at $j=4,5,6$ at most one of $2j+1,4j+1$ is prime. Hence the bad fraction is at most $1/(2j+1)$, by the one-small-prime argument of §9.1. This gives $1/9+1/11+1/13>89/325$.

For the remaining $\mathcal S$ cases apply BW. For an upper multiple $M$ of the inverse image order in $\mathrm{Sp}$, an order lower bound analogous to §13.2 is
\[
 1-[u^n]\exp\left(\sum_{j=1}^n\frac{u^j}{2j}
 \left(\frac{(M,q^j-1)}{q^j-1}+\frac{(M,q^j+1)}{q^j+1}\right)\right).
\]
In the case $|H|<q^{2n}$ enumerate every divisor of $\operatorname{lcm}_{1\le j\le n}(q^j-1,q^j+1)$ below $\gcd(2,q-1)q^{2n}$. This includes the effective gcd as in §13.2. To speed up the check let $X$ count cycles whose coordinate order does not divide the tested divisor. Its mean $\mu$ is the sum over both signs and lengths of their failure probabilities divided by $2j$. Marking two distinct cycles gives $\mathbb E[X(X-1)]\le\mu^2$, also for two cycles of the same length, by the ordinary factorial moments of cycle counts. Cauchy–Schwarz gives $\Pr(X>0)\ge\mu/(1+\mu)$ when $\mu>0$. The code rounds the terms of the mean down to millionths and stops early if the partial sum exceeds $89/236$. Otherwise it evaluates the exact coefficient. At rank 18 in the binary case all 491,478 divisors pass the mean test. Over the entire range just 23 divisors require the exact coefficient. The least of those exact lower bounds is $1996/6851$ at $(n,q)=(6,2)$ and effective divisor 3465.

The BW tabulated socles needed are $L_2(25)$ at $(6,2)$, HS at $(10,2)$, $\mathrm{Co}_3$ at $(11,2)$, $L_6(2),U_6(2)$ at $(17,2)$, and $U_5(2)$ at $(5,3)$. For each use the displayed order test with the upper multiples from the standard automorphism orders, including the scalar allowance in odd characteristic. The least bound exceeds $0.606$.

Finally the fully deleted permutation module in odd characteristic preserves a symmetric form, incompatible with the alternating form by absolute irreducibility. In characteristic two here $q=2$ and the degree $d$ is $2n+1$ or $2n+2$. The action extends to $S_d$, which induces the full automorphism group of $A_d$ in these degrees, and the centralizing scalars are trivial. Thus for $n\ge7$ in the finite range it suffices to use $M=(2n+2)!$ in the order test. The computed bounds exceed $0.299$. At $n=5,6$ compare the **multisets of orders of eigenvalues**. For a permutation cycle of length $2^s m$ with $m$ odd, order $d'\mid m$ occurs $2^s\varphi(d')$ times. Remove one eigenvalue 1 for odd permutation degree or two for even degree. Enumerate these signatures for both degrees by integer partitions. In the signed torus model each $j$-cycle contributes $2j$ copies of the order of its coordinate. The code uses the cycle through a specified letter recursively to compute their law. The mass outside the allowed signatures is $33497591/67232025$ and $1911198494/3025441125$ respectively. This completes the argument for rank at least five.

## 15. Small orthogonal ranks with reducible stabilizers

The following finite computation extends the subspace part of §12 to the small ranks. It uses `small_orthogonal.py`. We treat $4\le n\le19$ in dimension $2n$ and $3\le n\le19$ in dimension $2n+1$ for odd $q$. Use $B_2=C_2$ (symplectic rank two), $D_3=A_3$ and its unitary twist, and the rank-one isomorphisms in smaller dimensions. The split $D_2$ product gives no new simple group and the minus case reduces to $L_2(q^2)$. Here are the details of the extra calculation.

**One more spectral test.** To exclude totally singular spaces of dimension $n-1$ or $n$, count the self-reciprocal irreducible factors of degree $2d$ with multiplicity, separately for each $d\ge2$. If any one of those counts is odd, some such factor has odd multiplicity and must occur in the middle quotient. Its dimension exceeds the available three dimensions. We compute the probability of this condition using a bit mask with bit $d$ recording the parity of the count. No identification of individual irreducibles is needed.

In the split eight-dimensional group the parity test for these spaces is weak at $q=2,3$. For every field in this dimension use [triality of type $D_4$](https://pages.uoregon.edu/kantor/PAPERS/BGKprobability.pdf#page=17) instead. A graph automorphism permutes the three outer nodes, taking each of the two maximal totally singular space actions to the singular point action. This preserves the proportion of derangements. A totally singular 3-space has exactly two totally singular 4-space extensions, by the split plane quotient. They are in opposite families, which the simple group preserves individually, so its stabilizer lies in a 4-space stabilizer.

**Fields below 32.** For a signed cycle let $v=q^j\pm1$ be its torus order. For every divisor $d$ of $j$ compute counts in $\mu_v$ as follows, keeping the two spinor values separate in odd characteristic.

* For any $t$, $\mu_v\cap\mu_t$ has size $s=\gcd(v,t)$. In odd characteristic it is entirely in spinor value $+1$ when $v/s$ is even, and equally split otherwise.
* The number of elements of rank orbit length dividing $d$ is the size of the union for $t=q^d-1,q^d+1$, subtracting their intersection at $t=2$. Subtract the counts at all proper divisors to get the exact rank length.
* For the self-reciprocal degree-$2d$ count start with $t=q^d+1$, subtract $t=2$ and the previously computed self-reciprocal counts at proper divisors $e$ with $d/e$ odd. This is the half-turn argument of §7.3. The remaining rank-$d$ coordinates, apart from $1,-1$, are of paired type.

Use the cycle through a specified letter, of length $j$ with probability $1/n$, with the indicated sign and coordinate of total probability $1/(2v)$ per coordinate. Insert $j/d$ parts of size $d$ into the subset-sum mask. For the separate parity calculation toggle bit $d$ if the coordinate is self-reciprocal and $j/d$ is odd. Also record the occurrence of $1,-1$ in the paired spectrum for the line tests, and multiply the type and spinor signs. Start at rank zero with both signs positive. At each rank the script checks all total and conditioned masses. It uses the integer scale
\[
  2^n n!\prod_{i=1}^n(q^{2i}-1).
\]
The recurrence is integral because one of the last $j$ factors in the product has index divisible by $j$. As a cross-check, the script enumerates the exponents in each cyclic factor for both signs, $q=2,3,4,5$ and $1\le j\le6$, comparing the resulting orbit lengths and signs to the divisor calculation. It also verifies that the denominators of the individual event probabilities divide the corresponding orders of the groups $\Omega$ in the tested range.

Apply §12.2 with these exact probabilities. In the binary nonsplit plane test add half of the no-rank-one probability for the complement of rank $n-1$ of unchanged type. For nonsingular lines in dimension $2n+1$ use half the smaller of the two even-type avoidance probabilities at rank $n$ plus $1/q$ times the corresponding minimum at rank $n-1$. All tests after the triality reduction give at least $241/820$, the weakest occurring for the missing rank-one test at $n=4,q=3$ of minus type.

**Fields at least 32.** First give every signed cycle its full rank length. In this model a negative $j$-cycle for $j\ge2$ gives one self-reciprocal irreducible of degree $2j$ and a positive cycle gives none. The same finite recursion, now just on signs and cycle lengths, gives at least $7/24$ for each required missing-sum and parity probability. The model can fail only on a split cycle of length at least two for these tests. For $j<n$ a marked cycle's sign and coordinate are unconditioned because a further cycle can enforce both constraints. For $j=n$ use the factor 4 from §12.1. By expected counts, the total correction for either test is at most
\[
 \sum_{j=2}^n \frac{1+3\mathbf1_{j=n}}j\,s_j(32,j-1)<0.017 .
\]
The least lower bound after subtraction is $78569069/286024200>89/325$. Finally in an even-dimensional paired spectrum the probability of avoiding $1,-1$ is at least $1-\sum_{j=1}^n8/(j(32^j-1))$ by the same argument. Even half this suffices for the odd-dimensional line test. This completes the orthogonal subspace calculation.

## 16. The remaining ranks and small-group data

For nonsoluble maximal stabilizers we still need the irreducible cases in symplectic ranks 2–4 and orthogonal ranks below 20, and the families $G_2,{}^3D_4,{}^2F_4,F_4,E_6,{}^2E_6,E_7,E_8$. Put $t=89/325$. Work with the inverse image $K$ of a maximal stabilizer in a central cover. The fraction missed is unchanged. If the stabilizer meets the class of an element then it also meets the class of **every power**, in particular the semisimple part. The Lean theorem `power_sieve` gives a lower bound from any list of powers annihilating the elements of $K$. It allows the preliminary power to depend on the element.

The classification inputs for §§17–19 are Aschbacher's theorem, the geometric descriptions in Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Chapter 4, the small dimensional tables in [Bray–Holt–Roney-Dougal](https://research-portal.st-andrews.ac.uk/en/publications/the-maximal-subgroups-of-the-low-dimensional-finite-classical-gro/) (BHR), Chapter 8, and [Burness–Wang](https://arxiv.org/pdf/2611.15410) (BW), Theorem 1, Tables 1–2 and Definition 2.1. For the small-dimensional almost simple groups compare `C9SubgroupsSymplecticGroupGeneric` and `C9SubgroupsOrthogonalGroupGeneric` in [ClassicalMaximals 1.4](https://github.com/gap-packages/ClassicalMaximals/blob/main/gap/ClassicalMaximals.gi). Only maximals in the simple group are needed. An entry included solely because an outer automorphism makes a nonmaximal subgroup maximal may be discarded. Extra tests below are harmless.

### Small group inputs

Use the fusion formula of §2. `round2_classical.py` checks the following rows against the pinned library. The common parser reads multiline maximal lists, embedded square brackets in names and whitespace before fusion arguments. In particular `O7(3)M11` is included exactly once. The numbers count distinct source labels.

| Simple group | Labels | Minimum among these maps |
|---|---:|---:|
| $S_4(4),S_4(5)$ | 7, 8 | $3263/8160,\ 599/1300$ |
| $S_6(2),S_6(3)$ | 8, 10 | $4321/13440,\ 8836/22113$ |
| $S_8(2)$ | 11 | $3547381/10967040$ |
| $\Omega_7(3)$ | 15 | $1022501/2274480$ |
| $O_8^+(2),O_8^-(2),O_8^+(3)$ | 17, 8, 27 | $991/2025,\ 167663/342720,\ 126054481/251942400$ |
| $G_2(3),G_2(4),G_2(5)$ | 10, 8, 7 | $27145/66339,\ 36493/96768,\ 156517/406875$ |
| $ {}^3D_4(2),F_4(2)$ | 9, 14 | $7505/17199,\ 676499/1461915$ |
| $ {}^2E_6(2)$, only the $O_{10}^-(2)$ and $\mathrm{Fi}_{22}$ cases | 4 | $1533373944787/2826901389312$ |

Here $S_d(q)$ denotes the simple symplectic group and $O$ denotes a simple orthogonal group. For $S_6(2)$ the eight sources in the multiline library list represent the three parabolics, $O_6^\pm(2)$, $S_3\times S_6$ (symmetric groups), $U_3(3).2$ and $L_2(8).3$. At $S_6(3)$ the eleven entries have a repeated $L_2(13)$ label. For either embedding the lifted orders divide one of $12,14,26$, giving $111/280$ by §17. Other small isomorphisms include $S_4(2)'=A_6,\ S_4(3)=U_4(2),\ G_2(2)'=U_3(3)$. See §§2–3, 8 and 13. The Tits group is handled in §2, with equality. The use of library data presupposes the indicated group and fusion identifications.

## 17. Classical groups, signed cycles with order and multiplicity constraints

Use `signed.py`, `signatures.py` and `round2_classical.py`. Write $S,B,+,-$ for symplectic, odd orthogonal over an odd field, and the two even orthogonal types. Let $D$ be the natural dimension, $n=\lfloor D/2\rfloor$ and $q=p^a$. The rank ranges are $2\le n\le4$ for $S$, $3\le n\le19$ for $B$ and $4\le n\le19$ for either even type. Fields in §16 with complete fusion checks can be left out. Lower ranks reduce by isomorphisms, and even-field odd orthogonal groups are symplectic.

### 17.1. Exact order and primitive part tests

Use §§4 and 12.1. A cycle $(j,b)$ with $b=0,1$ has coordinate order parameter $v=q^j-(-1)^b$. The fraction with order dividing $M$ is $1/I$, where $I=v/\gcd(v,M)$. The average of this indicator times the spinor character is $1/I$ for $I$ even and zero for $I$ odd, by restricting the quadratic character to the subgroup of solutions. For local averages $c(j,b)$ use
\[
 f_0=1,\qquad f_k=\frac1k\sum_{j=1}^k f_{k-j}
      \frac{c(j,0)+(-1)^u c(j,1)}2 .
\]
For even orthogonal groups sum the $u=0,1$ answers with the second multiplied by the required type sign. Otherwise use only $u=0$. For orthogonal groups in odd characteristic add the same calculation with spinor weights. These additions impose exactly the conditioning of §12.1. Subtract from one. For a **list** of allowed divisors take the union before complementing, using inclusion-exclusion with intersections indexed by gcd. Thus the check works equally for multiples of the stabilizer order, exponent bounds, and lists of torus exponents.

Write $P_d(q)$ for the full primitive part of $q^d-1$ as in §9, and $l_d$ for the smallest prime $1\bmod d$. For $d\ge3$ let $i(d)=d$ for odd $d$, $d/2$ otherwise. A cycle supports $d$ if $d\mid j$ on a positive cycle or $d\mid 2j,\ d\nmid j$ on a negative cycle. If some prime power in $P_d(q)$ is missing from the allowed exponent, a supporting coordinate passes the divisibility test with probability at most $1/l_d$. Distinct $d$ use disjoint prime sets. These tests are independent within one cycle, across cycles, and of spinor norm since they involve odd primes. Thus for a set $E$ of missing degrees use
\[
 c(j,b)=\prod_{d\in E\text{ supported on }(j,b)}l_d^{-1}.
\]
This is `miss`. The sole empty primitive part for $d\ge3$ is $(q,d)=(2,6)$ by GM.

The fixed-order calculations are finite. For $d\ge3$, $P_d(q)\ge\Phi_d(q)/d\ge(q-1)^{\varphi(d)}/d$. Indeed the nonprimitive part of $\Phi_d$ divides $d$ by lifting the exponent. For an odd nonprimitive prime $\ell$ the only possible index is $\operatorname{ord}_\ell(q)\ell^h$ with $h>0$, contributing just one $\ell$. Here $\ell$ must be the largest prime of $d$. The prime 2 can occur nonprimitively only at a power of 2 and then gives one factor 2. The other inequality follows by factoring over the complex roots of unity. For $q\ge u$ use all $d$ with
\[
 (u-1)^{\varphi(d)}>d\prod_{\ell\equiv1\bmod d}\ell^{v_\ell(M)} .
\]
The code verifies these degrees suffice above the chosen cutoff and evaluates the smaller prime powers exactly.

### 17.2. The multiplicity test

Here $b$ denotes a prime extension degree. Choose a primitive prime for each eligible $d$ and require its presence in a coordinate. At $(q,d)=(2,6)$ use **divisibility by 9** since $2$ has order 6 modulo 9. This has probability at least $2/3$ on a supporting cycle and is independent of the other tests since 3 has binary order 2. In orthogonal ranks $n\ge5$ we use the weaker $2/3$ even over larger fields for this degree. The implications from the standard field, tensor and subfield structures are proved in [Appendix A](Classical.md) and [Appendix C](Certificates.md).

For each signed partition select $d$ only when just one cycle supports it and $b\nmid j/i(d)$ there. After taking the $b$-th power, provided the tested prime is different from $b$, the selected coordinate still has the tested divisor. Let $h$ be the least positive integer with $x^{q^h}=x^{\pm1}$ for the powered coordinate $x$. Then $i(d)\mid h\mid j$. It supplies a pair of reciprocal irreducibles of degree $h$ or a single self-reciprocal irreducible of degree $2h$, with multiplicity $j/h$ prime to $b$. No other cycle can supply one of these irreducibles. The following eligibility rules each make this impossible for an element of $K$.

* For odd $b$ in a restriction of scalars group, take $b\nmid d$ and $d\nmid b-1$. Thus $b$ cannot itself be the prime selected, and the irreducible degree is prime to $b$. The $b$-th power is linear over $\mathbb F_{q^b}$. Its characteristic polynomial over $\mathbb F_q$ is the product of $b$ field-conjugate polynomials. An irreducible of degree prime to $b$ stays irreducible, so its multiplicity must be divisible by $b$.
* For restriction of a symplectic or orthogonal isometry over $q^2$, take $4\nmid d$. Here $h$ is odd. A paired orbit is excluded as before. A self-reciprocal orbit splits into two irreducibles exchanged both by field conjugation and by inversion. The polynomial over $q^2$ is reciprocal, so the two multiplicities there agree and the multiplicity over $q$ is even. In this and the unitary case the square is an isometry for the extension form. For a trace presentation recover the extension form by evaluating on field multiples of one argument. The argument in [Appendix A, A3](Classical.md) proves reciprocity independently of that presentation in odd extension-space dimension.
* For the unitary subgroup extended by an involution, take $d\not\equiv2\bmod4$. For odd $d$ the orbit is paired and $h$ is odd. For $4\mid d$ it is self-reciprocal and $h$ is even, since $j/i(d)$ is odd and only a negative cycle can support this $d$ with that restriction. With $m(x)$ the multiplicity over $q^2$ one has $m(x)=m(x^{-q})$. In either case $x^q$ is in the orbit of $x$ under $x\mapsto x^{-q}$, by applying the map $h+1$ times. Thus $m(x)+m(x^q)$ is even.
* For the stabilizer of a complementary totally singular pair take $2\mid d$, $b=2$. The orbit is self-reciprocal. The square acts by a matrix and its inverse transpose, forcing even multiplicity.
* The same negative-cycle test works for a quadratic subfield $q=r^2$. In subfield coordinates an isometry has the form $cA$ with $A$ over $r$ and $c^2\in\mathbb F_r$ by the similitude equation. Its square has spectrum invariant under $r$-Frobenius. The latter must preserve the unique irreducible orbit carrying the specified divisor. It commutes with $q$-Frobenius and its square is a one-step shift on a cycle of even length, impossible.

For each test the code first tries just $i(d)>n/2$. There the only support is the indicated cycle of length $i(d)$ and sign, of weight $1/(2i(d))$, doubled for a full-length cycle of the required even orthogonal type. These events are disjoint. When needed it uses **all** signed partitions generated by deleting the cycle through a specified letter. Given the partition, an upper bound for failing every selected test is the product of individual failure bounds. The program checks normalization before averaging. There are 21 such full partition calculations.

## 18. Geometric stabilizers and special small dimensions

### 18.1. Geometry for $n\ge3$

Set $L=\{d\ge3:i(d)>n/2\}$, retaining only degrees supported in the ambient type and deleting 6 for both even orthogonal types at $n\ge5$. A primitive prime for $d\in L$ is at least $2i(d)+1>n$. Its presence in an isometry requires dimension at least $2i(d)$, because for odd $d$ the inverse Frobenius orbit is distinct. The same holds for a similitude by taking its prime part, which has multiplier 1.

* For $\mathcal C_2$ on nondegenerate blocks of dimension at least two, and for $\mathcal C_4,\mathcal C_7$ on tensors, all component dimensions are at most $\lfloor D/2\rfloor$ and the permutation degree is at most $n$. The factors act by isometries or similitudes on the respective factors, up to scalars. This follows by comparing the nondegenerate forms on the blocks or the tensor factors. In characteristic two the polar form suffices. Hence none of the selected primes occurs. This includes composite tensor bases such as $36=6^2$ in plus type, checked in [Appendix A](Classical.md). Use `miss` on $L$. For one-dimensional orthogonal blocks, scale the block vectors to the same norm by transitivity. Signed permutation matrices have exponent dividing $2\operatorname{lcm}(1,\ldots,D)$. Use §17.1. The complementary pair case uses §17.2.
* For $\mathcal C_3$ use §17.2 on the prime extension, including the unitary type. Degree $D$ itself gives a soluble semilinear group. The special cubic extension in symplectic dimension 6 is below.
* For $\mathcal C_5$ use §17.2 for a square field. For $q=r^b$ with $b$ an odd prime take for $d\in L$ an absolute primitive prime for $p^{ad}-1$. This is primitive of degree $bd$ over $r$, so the required dimension over $r$ is at least $2bi(d)>D$. Scalars cannot supply it. There is no Zsigmondy exception since $ad\ge9$.
* In $\mathcal C_6$ only the extraspecial 2-type is needed, $D=2^c$, $q$ odd. The projective kernel on the symplectic quotient has order at most $2^{2c}$ and the quotient is in $\mathrm{Sp}_{2c}(2)$. The lifted center has size at most two. For $D\ge8$ use $2^{2D}\prod_{j=1}^c(2^{2j}-1)$ since $1+2c+c^2\le2D$. For the remaining form subgroups, $\mathcal C_8$ in even-field symplectic groups, use the invariant forms of §11.2. Here $q\ge4$ and $n\ge2$, giving at least $(11/15-1/(2\cdot15^2))/2$ for either required sign. Only the counting part of §11.2 is needed.

There are 209 checks for the $L$ and multiplicity bounds, minimum $38890164/140590927$ in type $B$ at rank 16 and extension degree 3. This count omits the exceptions handled separately below.

**Split dimension 8.** Triality takes the complementary pair and unitary full-rank subgroups to subgroups stabilizing a nondegenerate 2-space. Indeed their connected algebraic subgroup is of type $A_3T_1$ from an outer-node deletion. The subsystem $e_i-e_j$ is sent by a diagram symmetry to the $D_3$ on three coordinates, whose derived group fixes exactly the complementary 2-space. This space is canonical and hence rational for the transformed Frobenius-stable subgroup, including the twisted form. Its full normalizer preserves the space. Likewise the irreducible $\Omega_7(q)$ or $\mathrm{Sp}_6(q)$ subgroups are triality images of nonsingular line stabilizers. Apply §15. All the split classes and their parameter restrictions are listed in [Appendix A, A4](Classical.md) using BHR Table 8.50. The $O_8^-(r)$ entry for $q=r^2$ is the graph-twisted subfield embedding. Of the three eight-dimensional modules one is fixed by the twisting transposition. Applying triality to use that module gives the natural scalar extension of the minus form. Its Witt index becomes 4 over $q$. Equivalently one can use the natural subfield copy and its triality images in the BHR list.

For any such quadratic subfield, use both signs of a 3-cycle, each of mass $1/6$. On the negative cycle the absolute primitive prime of degree $6a$ is at least 13 and is excluded over $r$. On a positive cycle let $x\in\mu_{q^3-1}$. If $x^2$ has rank length 3 the unique 3-cycle of reciprocal pairs must be preserved by $r$-Frobenius, whence $x^{2(r^3\pm1)}=1$. If the rank length drops, $x^2$ has rank length one and lies in $\mu_{q-1}$ since $\gcd(q+1,q^3-1)\le2$. Also $x\in\mu_{q-1}$ since $q^2+q+1$ is odd. At $r=2$ these possibilities give just the union of the order 7 and 9 subgroups, size 15. For $r\ge3$ use $(4r^3+r^2-1)/(r^6-1)<15/63$ by division by $r^6$. Thus the two signs give at least $(12/13+1-15/63)/6>t$. For $ {}^3D_4(r)$ with $q=r^3$, the same two cycles have absolute primitive primes of relative degrees 9 and 18 over $r$, absent by the order formula. They give at least $(6/7+12/13)/6$.

### 18.2. Symplectic dimension 4

Here $q\ge7$. The negative 2-cycle with a primitive prime of degree 4 gives at least $1/5$. Use it whenever the indicated subgroup misses this prime.

* For $\mathrm{Sp}_2(q)\wr S_2$, on a positive 2-cycle require $x^q\ne\pm x^{\pm1}$. Even the square cannot preserve the two planes individually, since all eigenvalues on a plane have $q$-power equal to themselves or their inverses. At most $4q$ of the $q^2-1$ coordinates fail. With the negative cycle the bound is $1/5+(1-4q/(q^2-1))/4$. The same test works for a quadratic subfield since the square has a unique 2-cycle on reciprocal pairs, which cannot have a commuting square root. Here take the absolute primitive prime on the negative cycle. For a cubic or higher odd prime subfield use absolute primitive degrees $4a,2a$ on the two cycles. For the exception $q=8$, even the multiple 60 of the exponent of $\mathrm{Sp}_4(2)$ passes.
* For the complementary pair and unitary groups add the mixed singletons $(x,y)$ of orders dividing $q-1,q+1$ respectively, weight $1/4$. Inside the linear subgroup one needs $y=\pm1$ or, respectively, $x=\pm1$, by the reciprocal or unitary multiplicity condition. Outside it the trace vanishes, since the two spaces over the algebraic closure are interchanged. Thus $y=-x^{\pm1}$ and both coordinates are signs. This gives at least $1/5+(1-2/6)/4$.
* For $\mathrm{Sp}_2(q^2).2$ take the two singletons, mass $1/2$. The square comes from a reciprocal pair and its $q$-conjugate, so $y=\pm x^{\pm1}$. For equal signs the conditional failure bounds are $4/(q-1),4/(q+1)$, and for mixed signs $4/(q^2-1)$ since both coordinates must be signs. Average in the ratio $1:1:2$ and complement.
* The symmetric cube of $\mathrm{SL}_2(q)$ has semisimple orders dividing $q\pm1$, so the first two-cycle test works. A Suzuki subgroup ($q\ge8$) misses all primes of $q+1$. A positive 2-cycle of order not dividing $q-1$ and the cases of two singletons with at least one negative and a specified negative coordinate nonidentity give $(1/4+3/8)q/(q+1)$.
* The extraspecial kernel has exponent 4 with quotient in $O_4^-(2)\cong S_5$ (the plus type also has orders dividing 4 or 6). Thus use $16,20,24$. For the covers of $A_6$ or $S_6$ use $8,10,12$, and for $2.A_7$ add 14, by the permutation orders downstairs. The minima for $7\le q<32$ are $17/60,9/20,9/20$. For $q\ge32$ the two 2-cycles alone give at least $(1-\sum M_i/(q^2-1))/2$.

### 18.3. Other small variable-field entries

In symplectic dimension 6 the group $\mathrm{Sp}_2(q^3).3$ has semisimple orders dividing $3(q^3\pm1)$. For $q=5,7$ use the exact list. For $q\ge8$ use the two signs of a 2-cycle, each of weight $1/4$. The allowed fractions are at most $2/(q^2+1)$ and $6q/(q^2-1)$ by gcd with the two displayed multiples. At $q=4$ the negative 2-cycle gives $4/17$. Add the positive 2-cycle with coordinate of order 15 and a singleton of order different from 5. This gives another $(8/15)(3/5)/4$. The linear subgroup misses 15. Outside it the characteristic polynomial is in $X^3$, by cyclic permutation of three spaces. The four eigenvalues of order 15 would need two eigenvalues of order 5 to complete the triples under multiplication by cube roots of unity.

For $G_2(q)$ in $S_6(q)$ for even $q$ or $\Omega_7(q)$ for odd $q$, semisimple orders divide $q^2-1,\Phi_3(q),\Phi_6(q)$ by the rank-two torus list. This also bounds the small Ree subgroup. Use the exact list at 4 and 5. For $q\ge7$ a negative 2-cycle with degree 4 gives $1/5$. On either full 3-cycle of order parameter $q^3\mp1$, the allowed subgroup sizes are bounded in union by $\Phi_{3\text{ or }6}(q)+(q\mp1)$ since the opposite quadratic factor is coprime to the torus order. Allow a factor 2 for spinor conditioning. Together this gives at least $1/5+(1-2(1/6+1/43))/3>t$.

## 19. Almost simple classical stabilizers

### 19.1. Dimensions at most 12

Here is the inventory used after geometry, §16 and the special entries in §18. The notation $L,U$ indicates the projective simple type. Small fixed groups in this table are tested with the **lifted multiples** in `fixed`. For the alternating and symmetric permutation cases use $2\operatorname{lcm}(1,\ldots,D+2)$, which allows a double cover too.

| Dimension and type | Fixed groups besides permutation cases | Variable groups or further test |
|---|---|---|
| symplectic 4 | $A_6,S_6,A_7$ | §18.2 |
| symplectic 6 | $A_5,S_5,L_2(7),L_2(13),U_3(3),J_2,A_7$ and indicated extensions | $L_2(q),G_2(q)$ |
| symplectic 8 | $L_2(7),A_6,L_2(17)$ and extensions | $L_2(q),L_2(q^3).3$ |
| orthogonal 7 | $\mathrm{Sp}_6(2)$ | $G_2(q)$ and its subgroups |
| orthogonal 8 | $O_8^+(2),{}^2B_2(8)$ for plus type | $L_3(q),U_3(q)$ with diagonal factors and the triality cases of §18.1 |
| orthogonal 9 | $L_2(8),L_2(17)$ | $L_2(q),L_2(q^2).2$ |
| orthogonal 10 | $L_2(11),M_{22}$ ($q=7$), also test $L_3(4)$ and binary $M_{12}$ | $\mathrm{PSp}_4(q)$ |
| orthogonal 11 | $L_3(3).2$ | $L_2(q)$ |
| orthogonal 12 | $L_2(11),L_2(13),L_3(3).2,M_{12}.2$ | permutation cases |

In the $L_2(q)$ and $\mathrm{PSp}_4(q)$ rows the long degrees $L$ are absent by order (the latter here has $n=5$). The cubic $L_2$ in symplectic dimension 8 misses degrees $4,8$, and the quadratic $L_2$ in dimension 9 misses $3,6,8$. The rank-two linear and unitary rows miss $4,6$ and $3,4$ respectively, adding 8 in minus type. The factors of order 2 or 3 in the indicated extensions cannot supply a primitive prime in these degrees. The program checks these missing-degree bounds separately.

For the fixed entries together with monomial, permutation and extraspecial cases at $n\ge3$ there are 85 cutoff tests and 132 individual field tests, largest cutoff 24. The minimum is $147/533$ for the signed permutation bound in dimension 9 over 3. For $L_2(13)$ in dimension 6 over 5 the order list $12,14,26$ is used even if the entry is absent. In the binary permutation rows where necessary use the orders $\operatorname{lcm}(\lambda)$ over partitions of $D+2$, which includes smaller degrees by adding fixed points. For binary $M_{12}$ intersect these with divisors of 95040 by gcd, giving $1499/3927$. For the fully deleted module of minus dimension 10 over 2 compare the eigenvalue-order multiset of §14.2 with permutations of degrees 11 and 12, now conditioning on negative type. This gives $136801/309825$. For the general deleted modules the permutation action extends to the symmetric group, and absolute irreducibility leaves only scalars in the centralizer. With the invariant form fixed these scalars are signs.

### 19.2. Orthogonal dimension at least 13

For $q\ge3$ apply [GM Theorem 2.2](https://agag-malle.math.rptu.de/~malle/download/unitrip.pdf#page=4) with $e=2j>n$, on negative cycles. Then $e>D/2$. The natural classical overgroups in alternative (1) cannot give a proper group of this class, by the preserved form and dimension. An extension structure would be centralized by the perfect residual since the field quotient is cyclic, contradicting absolute irreducibility. A subfield normalizer contradicts the field-of-definition condition for the perfect residual. GM Table 1 stops at dimension 9. Thus the qualifying divisors of §9.1 are excluded. Use primitive primes of $q^e-1$. By GM Lemma 2.1 the primitive part is greater than $2e+1$ for this range ($e\ge8$, $q\ge3$). The nonqualifying probability is at most
\[
 b_e=\begin{cases}
 (3e+1)/((e+1)(2e+1))& e+1,2e+1\text{ both prime},\\
 1/(e+1)&\text{otherwise}.
 \end{cases}
\]
Indeed nonqualifying orders on the primitive part can only be 1 or one of those two primes. If only one such prime occurs in the part, its cofactor is at least $e+1$. If both occur, count the union of the two subgroups.

Average using §17.1. Dimension 13 alone gives $359/1287$. Except in plus ranks $8,10,12$ the minimum is $361276297/1298774925$. In the three exceptions use BW. When $|H|<q^{2n}$, the lifted order is below $2q^{2n}$. But
\[
 \prod_{d=3}^{n} P_d(q)>2q^{2n}.
\]
The factors are pairwise coprime. The script evaluates the product for $3\le q<32$, and above that uses §17.1 at 32 with $\sum_{d=3}^n\varphi(d)>2n$ and monotonicity of $(q-1)/q$. At least one additional degree is missing in the sense of §17.1. On a cycle carrying two tests take the smaller failure bound. Trying every extra degree gives minimum $18877/62205$.

For the large BW rows in dimensions 16, 20 and 24, the defining-characteristic possibilities from Table 2 are covered by $L_5^\pm(q)$, $L_6^\pm(q)$ on the third exterior power in characteristic 2, $\mathrm{PSp}_4(q^2)$, $\mathrm{Sp}_8(q)$ and $\Omega_9(q)$. Here and below $L_d^-$ means $U_d$. The symplectic and odd orthogonal rows use basic degrees at most 8. For $L_5^\pm$ and $L_6^\pm$ the largest possible cyclotomic index is 10, since $q^5+1$ contains $\Phi_{10}(q)$. The respective ambient ranks are 12 and 10. Thus in every row the negative-cycle degrees $2j>n$ are excluded. For positive odd degrees observe that $\mathrm{Sp}_8,\Omega_9,\mathrm{Sp}_4(q^2)$ have only the even basic degrees $2,4,6,8$ or $4,8$, hence no odd primitive degree above 3. The $L_5^\pm$ row occurs in dimension 24 and $L_6^\pm$ in dimension 20, where $j>n/2$ gives odd $j\ge7$. Thus **all** of $L$ are absent when using absolute primitive primes. Such primes have order $ad$ over $p$, are larger than $4a$ here and miss the diagonal, graph and field factors as well. Use the same $L$ calculation as for blocks. The cross-characteristic row is $\mathrm{Co}_1$ at $q=3,5$ in dimension 24. The program tests twice its order.

For $q=2$ use BW directly. When $|H|<2^{2n}$ branch on every supporting $d\ge3$ other than 6. Either $P_d(2)$ divides the order, multiplying the required order by this coprime factor, or it does not, appending a missing degree. Stop when the growing product reaches $2^{2n}$ or `miss` exceeds $t$. This is an exhaustive covering even if only part of a prime power is missing. Across the two signs at ranks 7–19 the tree visits 3,216 nodes and terminates with 867 probability leaves plus the size exclusions. Its weakest accepted probability bound is
\[
 \frac{52794}{192763}=\frac{89}{325}+\frac{2143}{192763\cdot325}
\]
at plus rank 12 with missing degrees $7,8,11$. The comparison uses exact integers.

For clarity, here is the binary BW Table 1–2 inventory determining the other order checks. In Table 1 the pairs (signed rank, socle) are $(-14,\mathrm{Ru}),(+12,\mathrm{Co}_1),(+11,\mathrm{Co}_2),(+11,\mathrm{McL}),(+10,U_4(3)),(-7,G_2(3))$. In Table 2 allow **both** signs at each listed rank, dropping powers of 2 from the required automorphism orders if desired.

| Socles | Ranks |
|---|---|
| $L_d^\pm(2)$, $d=4,5,6$ | $7,12,17$ respectively, also 10 for $d=6$ |
| $\mathrm{Sp}_6(4)$ | 18 |
| $\mathrm{Sp}_6(2),\mathrm{Sp}_8(2)$ | 7 for the first, 8 and 13 for the second |
| $\Omega_{12}^+(2),F_4(2)$ | 16 and 13 respectively |

These give 34 tests with minimum $9810297/24208613$. The remaining BW alternative is the fully deleted permutation module, already included in `fixed`. This ends the classical inventory.

## 20. Exceptional groups, torus computations and how to use them

All remaining arguments use the simple quotient of the simply connected finite group. Write $W$ for the absolute Weyl group and $F$ for the defining endomorphism. We use the rational maximal torus parametrization and semisimple averaging by [Niemeyer–Praeger, Theorem 1.3](https://doi.org/10.1016/j.jalgebra.2010.03.018) for a connected reductive group with Frobenius, with the pair count below for the twisted groups as well. The [Niemeyer–Popiel–Praeger formulation](https://arxiv.org/pdf/1205.1454#page=8) assumes the classical list of its Hypothesis 2.1. See also [Burness–Korhonen](https://arxiv.org/pdf/2503.03423) (BK), §2. The procedure is to sample a class of the Weyl coset with weight its size divided by $|W|$, and then a uniform element of the corresponding finite torus. The induced distribution of semisimple conjugacy classes equals that of the semisimple part of a uniform group element.

For the counting justification, an $F$-stable algebraic maximal torus of type $w$ (counted as a subgroup of the algebraic group even when its fixed-point group is very small) has $|G|/(|T^F||C_W(wF)|)$ rational conjugates, with $G$ here the upstairs group. Thus each pair consisting of a rational torus and an element of its fixed points has mass $1/|G|$. For fixed semisimple $s$ the tori containing it are the rational maximal tori in its connected centralizer. Their number equals the number of rational unipotents in that centralizer, by the torus and unipotent counting theorems of Steinberg. The centralizer is connected by simple connectedness. This also shows why it is enough to give a **sufficient** condition on a pair, provided its element cannot meet the subgroup. Some of our conditions need not be necessary on every torus through that element. The normalizer used for the count is $N_{\mathbf G}(\mathbf T)^F$, with quotient by $\mathbf T^F$ of order $|C_W(wF)|$ by Lang’s theorem on the torus. Central quotients are taken only after sampling upstairs.

### 20.1. Data, lattice and exact arithmetic

`weyl.json` consists of triples (class size, order, word) extracted from the [CHEVIE tables in Chevie.jl](https://github.com/jmichel7/Chevie.jl/tree/master/src/tbl), files `weylg2.jl`, `weyl3d4.jl`, `weylf4.jl`, `weyl2f4.jl`, `weyle6.jl`, `weyle7.jl` and `weyle8.jl`. The mathematical class data are credited to the CHEVIE team. The optional command `python -B check_chevie.py PATH_TO_TBL` compares those records with a local Chevie.jl `src/tbl` directory. It matched all 246 records in the seven source files used here. `weyl.py` builds the simple reflections on the root lattice from the Cartan matrix, using CHEVIE numbering. A 0 in a compressed word expands to one pass through the simple generators, in reverse order for $E_7$. For triality include the outer three-cycle. For $ {}^2E_6$ take negatives of the split matrices because the diagram involution is minus the longest element. For the Ree group use the scaled reversal on the two root lengths as implemented in `weyl`.

In the ordinary and graph-twisted cases let $A$ be the resulting finite-order matrix and $D(A)$ the multiset of cyclotomic indices of its characteristic polynomial. The torus has order $\prod_{e\in D(A)}\Phi_e(q)$, with multiplicities. Its invariant factors are the Smith factors of $qA-I$. This follows from the character lattice description of the fixed torus. For simply laced groups using the root instead of the weight lattice gives the same factors. The dual action is inverse transpose, and multiplication by the integral automorphism $A$ and transposition preserve Smith factors. More explicitly the weight action gives the Smith form of $qI-A$, equivalent in invariant factors to $qA-I$ for conjugate inverse actions. For the split rows every Weyl element is conjugate to its inverse, and the same holds after multiplying by $-I$ in $ {}^2E_6$. In triality the two lattices differ by index 4, and the triality action on the discriminant group $(\mathbb Z/2)^2$ cycles its three nonzero elements, so $qA-I$ is invertible on that quotient for every $q$. For $F_4,G_2$ there is no lattice discrepancy. In $ {}^2F_4$ the operator is $\sqrt{q/2}\,A-I$ with the scale already included in $A$ as above.

The check verifies total class sizes, the indicated matrix orders or cyclotomic factorizations, and the identity
\[
 \sum_A \frac{w_A}{|T_A^F|}=\frac{q^N}{|G|_{p'}}
\]
where $w_A$ is the class weight and $|G|_p=q^N$. This is the total torus count. For rank $n$ and $k$ rows the ordinary identities are evaluated at more than $nk+248$ distinct integers, exceeding the degree after clearing denominators. The Ree identity and all eleven Ree torus polynomials are checked symbolically. The numbers of classes used are $6,7,25,25,25,60,112,11$ in types $G_2,{}^3D_4,F_4,E_6,{}^2E_6,E_7,E_8,{}^2F_4$ respectively. For $G_2,{}^3D_4,F_4,{}^2F_4,E_6$ the script also traverses conjugation by each simple reflection on the actual matrices. The disjoint orbits have exactly the recorded sizes, exhausting 12, 192, 1152, 1152 and 51840 matrices respectively. Negation gives the same orbits up to sign for the twisted $E_6$ coset. The [root-set enumeration](weyl_classes.py) verifies the class sizes and exhaustion independently for $E_7,E_8$. See [Appendix C, C1–C2](Certificates.md).

For invariant factors $c_i$ the fraction killed by $m$ is $\prod_i\gcd(c_i,m)/c_i$. `exc` uses this and the gcd union calculation of §17.1. A second useful observation is that every element in a torus with matrix $A$ has order dividing
\[
 M(A,q)=\prod_{e\in\operatorname{set}D(A)}\Phi_e(q).
\]
Here indices are used **without repetition**. The square-free polynomial $\prod_e\Phi_e(X)$ annihilates $A^{-1}$, which acts as $q$ on the lattice quotient. This argument works on every isogenous lattice, also for a torus in a reductive subgroup with central factors. A semisimple element of a parabolic is conjugate into its Levi by coprime complementation in the unipotent radical.

### 20.2. Three uniform bounds

**Missing primitive primes.** In an ambient row take $J=\operatorname{set}D(A)\setminus\{1,2\}$. Suppose the stabilizer order, including the central kernel, cannot contain primitive primes of degrees outside a set $S$. Its defining characteristic part is irrelevant. For each $e\in J\setminus S$ choose one such prime. The probability of missing the subgroup is at least
\[
  B_G(S)=\sum_A w_A\left(1-\prod_{e\in J\setminus S} l_e^{-1}\right).
\]
Indeed in a uniform finite abelian group the components at distinct primes are independent and the chance of a trivial component at a dividing prime is at most its reciprocal. All rows with $q=2$ using this bound include $6$ in $S$. To read $S$ from a group order, include the divisors $e\ge3$ of each $j$ for $q^j-1$, and the divisors of $2j$ not dividing $j$ for $q^j+1$. Component group primes at most 7 need at most $\{3,4,6\}$. A scalar factor dividing $q\pm1$ adds no degree.

**Fixed orders.** A row is cyclic whenever some integral vector $v$ has $v,Av,\ldots,A^{n-1}v$ as an integral basis. The lattice quotient is then generated by $v$ since $A^{-1}$ acts as $q$. Testing just coordinate vectors gives the following usable total weights $c_G$. For any fixed multiple $m$ of the lifted subgroup order the lower bound from these rows alone is $c_G(1-m/(q-1)^n)$, by the eigenvalue bound for the determinant. `exceptional_orders.py` uses this for $q\ge u$ and the exact Smith factors for every smaller relevant prime power. It intersects each supplied order with the exponent of all the ambient tori and removes duplicates. It allows central factors $\gcd(3,q\mp1)$ for $E_6^\pm$ and $\gcd(2,q-1)$ for $E_7$.

| Type | $c_G$ | $u$ | Effective finite tests |
|---|---:|---:|---:|
| $G_2$ | $7/12$ | 256 | 150 |
| $F_4$ | $3/8$ | 300 | 502 |
| $E_6$ | $181/360$ | 64 | 199 |
| $ {}^2E_6$ | $181/360$ | 64 | 152 |
| $E_7$ | $913/2520$ | 128 | 833 |
| $E_8$ | $2719/5040$ | 256 | 16,830 |

**Subfields.** Write $q=r^b$, $b$ prime. Use the list of $M(A,r)$ over the subfield type. Include a multiplier $h=9$ for $E_6^\pm$ or $4$ for $E_7$, allowing both the diagonal extension and lifted center, otherwise $h=1$. The divisibilities and rational forms for each row are given in [Appendix B, B1](Exceptional.md). For a subgroup of adjoint type one can also use the adjoint torus directly. For $E_6$ include the twisted form over the square root, and for $ {}^2E_6$ take odd extension degree. The separate Ree inclusion in $F_4$ is treated in §22. If there are $k$ subfield rows then for $q\ge64$ the bound is
\[
 c_G\left(1-hk/7^n\right),
 \qquad \frac{r+1}{q-1}\le\frac1{\sqrt q-1}\le\frac17.
\]
Indeed each allowed exponent is at most $h(r+1)^n$ and we may add the allowed fractions. For $ {}^3D_4$ the cyclic weight is $3/4$ and $k=7$. All these bounds exceed $t$. Below 64 the script enumerates $r\le7$ a prime power and $b=2,3,5$ with $r^b<64$, using `exc`. It overchecks some impossible subfields as well.

## 21. A Weyl quotient test for $G_2$ and $F_4$

This addresses the cases where orders alone give a poor bound. In $F_4$ kill the simple reflections of one root length and send the two others to the standard adjacent transpositions of $S_3$. In $G_2$ do the same with one surviving reflection and target $C_2$. These are homomorphisms by the Coxeter relations. Write $\pi$ for either projection and $R$ for the roots of the **surviving** length.

Suppose $s$ lies in a rational maximal torus $T$ of type $w$, and $\alpha(s^m)\ne1$ for every $\alpha\in R$. Then every rational maximal torus through $s^m$ has the same projected class as $T$. In fact such a torus is conjugate to $T$ by some $x\in C(s^m)^\circ$ over the algebraic closure. The change in the Frobenius representative is multiplication by the Weyl image of $x^{-1}F(x)$ in this centralizer, up to a change of reference by conjugation. Its Weyl group is generated by reflections in roots vanishing on $s^m$, all killed by $\pi$. This proves the assertion. For a connected rational maximal-rank subgroup a rational semisimple element lies in one of its rational maximal tori, which also has full ambient rank. This criterion therefore excludes conjugacy even if the centralizer is larger than a torus.

For $F_4$ take $m=1$ and require a projected 3-cycle, of mass $1/3$. A standard parabolic Levi omits a simple reflection, so retain the length of an omitted node. For $B_4$ retain short roots. Only one simple reflection of its Weyl group survives. For $C_3A_1$ retain long roots. The long simple reflection in $C_3$ and the $A_1$ reflection commute, so their projected group has no 3-cycle. These are split connected maximal-rank subgroups, including the rational diagonal factors of the central products. The dual embeddings in even characteristic use the opposite projection. Equivalently apply the graph isogeny, preserving the derangement proportion.

For $G_2$ take $m=2$ to get inside the connected $A_2$ of an $A_2.2$ normalizer. Kill the reflections of this subsystem. In the split case all its torus types project trivially. In the unitary case they lie in the other coset since the graph twist is represented by $-I$ modulo $W(A_2)$, with nontrivial projection. Require the opposite value in each case. This also works for the other root length in characteristic 3. Either selected set has mass $1/2$.

**Checking the root exclusions.** On the character lattice of $T$, set $X=qA-I$. The kernel of $m\alpha$ has fraction $1/d$ where $d$ is the denominator of $X^{-1}m\alpha$ modulo the lattice. Sum these fractions over distinct kernels, truncating the loss at 1 separately on each row. In `projections.py` two primitive numerator vectors modulo the same $d$ give the same cyclic subgroup if and only if every two-row minor vanishes modulo $d$. Indeed their coordinates individually generate the unit ideal, so a Bézout combination exhibits the unit multiple. Thus removing repetitions is valid even for composite $d$.

Normalize short root length to one. The least nonzero norm in the root lattice is one, as is also seen in the standard planar $G_2$ and four-coordinate $F_4$ models. Since $A$ is an isometry, $d\ge(q-1)/(2m)$ by applying $qA-I$ to a nonzero lattice vector. There are at most 3 and 12 root pairs respectively. Hence for $G_2$ at $q\ge32$ use $(1-12/(q-1))/2$, and for $F_4$ at $q\ge150$ use $(1-24/(q-1))/3$. At smaller prime powers the two $G_2$ projections for $q\ge7$ give at least $1751/5472$ and $1403/4128$ according to the selected coset. For $F_4$, $q\ge3$, the minimum is $22247/79716$ at 3. All are above $t$.

## 22. The four exceptional types of rank at most four

For the low-rank lists use [BK, Remark 2.16 and §5](https://arxiv.org/pdf/2503.03423#page=15), including its references to Cooperstein, Kleidman, Malle and BHR Tables 8.30, 8.41, 8.42 and 8.51. For $F_4$ and the additional Ree case use [Craven, Tables 1, 7, 8 and Remark 4.11](https://arxiv.org/pdf/2103.04869). Soluble stabilizers are already covered by BF.

### 22.1. $G_2(q)$, $q\ge7$

Parabolics, $A_1A_1$ and $\mathrm{PGL}_2(q)$ have $S=\varnothing$ in §20.2, giving $2/7$. The $A_2$ normalizers are covered by §21 and the subfields by §20.2. For the fixed groups use $2^3.L_3(2)$, $U_3(3).2$, $L_2(8)$ and $L_2(13)$ with the full automorphism multiples for the last two. See also the [odd-field inventory in Table 1 here](https://arxiv.org/pdf/1501.07495). The $J_2$ case at 4 is in §16.

Both reflection rows of order $q^2-1$ are cyclic, total weight $1/2$ (the script checks a unimodular basis on each). At $q=11$ the group $J_1$ has elementary abelian Sylow 2-subgroups, from its involution centralizer $2\times A_5$ and order 175560, see [Hartley, Hubard and Leemans, §2.3](https://emis.de/ft/43964#page=4). Indeed $|J_1|_2=8$ and the centralizer contains $C_2\times V_4$. So only orders dividing 30 can occur in those cyclic tori of order 120, giving $3/8$. For the small Ree subgroup $q\ge27$, the semisimple orders divide $q\pm1$ or $q\pm\sqrt{3q}+1$ by its torus list. The latter two divide $\Phi_6(q)$, coprime to $q^2-1$ here. The mixed tori alone give at least $(1-2q/(q^2-1))/2$.

### 22.2. $ {}^3D_4(q)$, $q\ge3$

Use regular semisimple elements in the three rows $\Phi_{12},\Phi_3^2,\Phi_6^2$. Each lies in a unique maximal torus, and none of the three torus matrices has eigenvalue $1$ or $-1$. A semisimple element of a rational parabolic is conjugate into a Levi, where the split central direction gives eigenvalue $1$. For the $A_1(q)A_1(q^3)$ row in even characteristic, use [BK, proof of Proposition 5.4](https://arxiv.org/pdf/2503.03423#page=29). In the subsystem of four orthogonal $A_1$ factors triality permutes three and fixes one, on which the Weyl element acts by a sign.

For odd $q$, [BHR, Table 8.51](https://www.cambridge.org/core/books/abs/maximal-subgroups-of-the-lowdimensional-finite-classical-groups/tables/E93516E412E7226B7535F385BED059C1) gives a normal central product $\mathrm{SL}_2(q^3)\circ\mathrm{SL}_2(q)$ of index two. Its center has order two since the quotient by the common central involution is a product of centerless projective groups, also at $q=3$. This involution is characteristic in the product and hence central in the full stabilizer. By connectedness of semisimple centralizers in the simply connected group, the centralizer of any selected regular element is its rational torus. All three torus orders are odd, which excludes the whole stabilizer including its other coset.

For $q\ge4$ the regular-element counts in [BF, proof of Lemma 4.11, Case 5](https://arxiv.org/pdf/2409.01043#page=29) give a combined contribution
\[
 \frac1{24}\left(
 6\frac{q^4-q^2}{\Phi_{12}}+
 \frac{q^4+2q^3-q^2-2q}{\Phi_3^2}+
 \frac{q^4-2q^3-q^2+2q}{\Phi_6^2}
 \right)>\frac{29}{100}.
\]
The script clears denominators after $q=4+x$ and checks positive coefficients. At $q=3$ it enumerates the homomorphisms of the character quotient to $\mathbb Q/\mathbb Z$ as $(3A-I)^{-T}\mathbb Z^4/\mathbb Z^4$ and tests nonvanishing on all 24 roots. The regular counts are $72/73,120/169,24/49$, weighted by $1/4,1/24,1/24$, giving $179280/604513$.

For the $A_2$ types (including the accompanying cyclic torus when present), one of $S=\{3\},\{6\}$ suffices, giving $201/364$. The torus normalizers are soluble. For $G_2(q)$ use the $\Phi_{12}$ row and the cyclic $(q^2-1)\Phi_3$ row, both of weight $1/4$. The former has an excluded primitive prime of degree 12. On the latter the allowed fraction is at most
\[
 \frac{q^2-1+\Phi_3+\Phi_6}{(q^2-1)\Phi_3}\le\frac3{q^2-1}.
\]
Thus $(12/13+1-3/8)/4$ suffices. Subfields use §20.2.

### 22.3. $ {}^2F_4(q)$, $q=2^a$, $a\ge3$ odd

Put $s=\sqrt{2q}$, $A_\pm=q^2+q+1\pm s(q+1)$, $C_\pm=q+1\pm s$. Then $A_+A_-=\Phi_{12}(q)$ and $C_+C_-=\Phi_4(q)$. The rows $A_\pm$ each have mass $1/12$, the row $\Phi_6$ has mass $1/6$ and the mixed rows $(q-1)C_\pm$ each have mass $1/8$. Both $A_\pm$ rows are cyclic. The program verifies that the scaled lattice matrix minus identity has a $3\times3$ minor of $-1$ or two such minors differing by 1 as polynomials, so the first three Smith factors are 1. Compare [BF, Case 4](https://arxiv.org/pdf/2409.01043#page=28). Each prime of $A_\pm$ has order 12 for $q$ since $2,3$ do not divide $\Phi_{12}(q)$. Each prime of $C_\pm$ has order 4.

* For parabolics, the Suzuki wreath product and $\mathrm{Sp}_4(q).2$, the only possible nontrivial degrees are 4. Use the $A_\pm$ and $\Phi_6$ rows, giving $(12/13+6/7)/6>t$.
* For the unitary normalizers use the $A_\pm$ and the mixed rows, giving $(12/13)/6+(4/5)/4$.
* For a subfield $q=r^b$, $b$ an odd prime, the absolute primitive prime of degree $6a$ has order $6b$ over $r$ and is missing. The intersection of either $A_\pm$ with the subfield order divides $\Phi_{12}(r)$. Indeed a prime of order 12 over $q$ has order divisible by 12 over $r$, so only that factor of the subfield order can contribute. Now $\Phi_{12}(r)<r^4\le q^{4/3}<q^2/2\le A_-$ since $s\le q/2$. Thus each cyclic row loses at most $1/13$ to the subgroup. This gives the first bound again.
* Torus normalizers are soluble. For the additional $\mathrm{PGL}_2(13)$ classes at 8 the Smith calculation with 2184 gives $34485416/51723225$.

### 22.4. $F_4(q)$, $q\ge3$

Use §21 for parabolics, $B_4$ (including its dual) and $C_3A_1$. For $ {}^3D_4(q).3$ use $S=\{3,6,12\}$. For the two $A_2^2$ forms, $A_1G_2$, $G_2$ and $\mathrm{PGL}_2$ use $\{3,6\}$, and for the large Ree inclusion use $\{4,6,12\}$. Here the subgroup is $ {}^2F_4(q)$ with $q$ an odd power of 2, in the corrected convention of Craven’s erratum (iii) to Table 8. The least bound is $563/2040$. Subfields use §20.2. The fixed rows are $3^3.\mathrm{SL}_3(3)$, $ {}^3D_4(2).3$ and the $L_2(r)$ entries for $r=8,13,17,25,27$, including automorphisms.

For $D_4.S_3$ take the sixth power into the connected split $D_4$. Its torus exponents divide one of the products for $\{1,2,4\},\{1,3\},\{2,6\}$ by even signed partitions of 4. For $3\le q<19$ the exact list of exponents multiplied by 6 gives at least $735359/2633582$. For larger fields the missing degrees 8 and 12 give $16/(17\cdot8)+12/(13\cdot12)$. Add one cyclic row each of types $\{1,2,3\},\{1,2,6\}$, each of weight $1/12$. A primitive prime of degree 3 or respectively 6 in the coordinate forces the matching allowed multiple $6(q^3\mp1)$. Hence the extra contribution is at least $(6/7-6/(q-1))/6$. The combined lower bound is at least $7849/27846$.

## 23. The $E$ series

Use §20 throughout. The non-subfield calculations in `round2_exceptional.py` are `support` for the sets $S$ and `templates` for the restrictions on simultaneous degrees in one torus. As a cross-check, `check_inventory` converts 73 lists of basic order factors into primitive degrees and checks containment in the indicated supersets. In particular the triality factor in $F_4$ is $(q^{12}-1)/(q^4-1)$, so degree 4 cancels. The order list for fixed groups is in `exceptional_orders.py`. For a socle $L_2(r)$, $r=p_0^f$, we always allow $fr(r^2-1)$, the full automorphism order. For $L_d^\epsilon(r)$ we can use $2f$ times the order of $\mathrm{SL}_d^\epsilon(r)$, where the minus sign means special unitary.

### 23.1. $E_6^\epsilon(q)$

Use [Craven, Tables 2–3 and 9–10](https://arxiv.org/pdf/2103.04869#page=68). Write $R=\{3,4,6,8,12\}$. The following supersets of degrees cover the positive-dimensional rows apart from the $D_5$ cases and subfields.

* Use $R$ for $F_4,C_4,D_4$ with tori (including twisted $D_4$), the smaller Levis and the nonmaximal-rank $A_2,G_2,A_2G_2$ types. For $ {}^3D_4$ with torus one may use $\{3,4,6,12\}$. The torus normalizers in the two tables have torus factors supported on $1,2,3,6$ and component primes at most 5.
* For $A_5^\epsilon$ with an $A_1$ or torus, and $A_4$ in a parabolic, use $\{3,4,5,6\}$ for plus and $\{3,4,6,10\}$ for minus. The other parabolic products of smaller factors lie in the preceding bounds.
* For $A_2^3$ with the various permutations and graph actions, the rows with a pair exchanged use $L_3(q^2)$ alongside an $A_2$ and fit $R$. The 3-cycle gives $L_3(q^3)$ or $U_3(q^3)$, handled by $\{3,4,6,9\}$ or $\{3,4,6,18\}$ respectively. The untwisted product fits $R$.

These tests give at least $60/209$. The fixed groups are $M_{12},J_3$ for plus type, the Tits extension, $3^{3+3}.\mathrm{SL}_3(3)$ and $L_2(r)$ for $r=8,11,13,19$ as applicable, and the $\mathrm{Fi}_{22}$ cases in §16. The script uses the actual $J_3$ order in the plus row of Craven's Table 2.

For a $D_5$ parabolic of plus type or the $D_5^-T_1$ subgroup of minus type, use the signed permutation model of the indicated $D_5$ type. Neither 12 nor $e=9$ (plus), $18$ (minus) can occur, and one torus cannot have **both** 3 and 6. To carry both needs a positive cycle of length divisible by 6 or two cycles of length at least 3. The additional central torus contributes only $1$ or 2. In the ambient Weyl list the three disjoint events of containing $e$, containing 12, and containing both 3 and 6 have weights $1/9,1/12,1/8$. A primitive prime of degree $d\ge3$ cannot arise from a different index $f$ in the small templates unless $f=d\ell^j$ for the same prime $\ell$, by lifting the exponent. The smallest such index is 20, beyond this list. Thus on the third event it suffices that the torus element has some primitive divisor of each degree 3 and 6. See [Appendix C, C3](Certificates.md) for the Weyl stabilizer, connected rational group and the action on the central line.

For $q=3,4$ the two primitive parts are 7 and 13 in some order. At $q\ge5$ they are at least 11 and 7, since $P_3\ge(q^2+q+1)/3$. The respective components are independent, giving the lower bound
\[
 \frac{18}{19\cdot9}+\frac{12}{13\cdot12}+\frac18\frac67\frac{10}{11}
 =\frac{10635}{38038}>t .
\]
For $E_6(2)$ apply `exc` with $M$ from each even signed partition of 5 augmented by degree 1. This gives $582931/1853397$. The twisted binary case uses the $O_{10}^-(2)$ fusion of §16.

### 23.2. $E_7(q)$

Use [Craven, Tables 1.1, 1.2 and 4.1](https://arxiv.org/pdf/2201.07081) and [BK, Remark 2.16(f)](https://arxiv.org/pdf/2503.03423#page=15). Put
\[
 E=\{3,4,5,6,8,9,12\},\qquad U=\{3,4,6,8,10,12,18\}.
\]
The following entries include the component factors of the normalizers.

| Types, allowing a central torus or the indicated small factors | $S$ |
|---|---|
| $A_7^+$, linear Levi factors down to $A_6$ and smaller split products | $3,4,5,6,7,8$ |
| $A_7^-$, unitary $A_5 A_2$ | $3,4,6,8,10,14$ |
| $D_6$ with $A_1$ or torus, $D_5A_1$ in a Levi | $3,4,5,6,8,10$ |
| $E_6^\pm$ with torus, including the parabolic | $E$ or $U$ |
| $L_2(q^7).7$ | $3,4,6,7,14$ |
| remaining rows | $R$ |

The last row covers $D_4A_1^3$, $ {}^3D_4(q)L_2(q^3)$, $A_1^7$, split or inverted torus normalizers, $A_1F_4,G_2C_3,A_1G_2,A_1^2,A_2^\pm,A_1$ and the local $D_4,{}^3D_4$ rows. For instance the $7$ in the component group of $L_2(q^7).7$ can supply degrees 3 or 6. The least bound from these sets is $1706/6061$. The fixed checks include $M_{12},\mathrm{HS},\mathrm{Ru},U_3(3),U_3(8)$ with the specified outer extensions, also $M_{22}.2$ and **every** prime power $4\le r\le37$ for $L_2(r)$. Consequently the undecided occurrences of some $L_2$ entries need no separate existence decision.

### 23.3. $E_8(q)$

For the structure of the maximal lists see [BK, Remark 2.16(g), Table 6 and Lemmas 9.2–9.6](https://arxiv.org/pdf/2503.03423) and [Liebeck–Saxl–Seitz, Tables 5.1–5.2](https://www.math.uni-bielefeld.de/~baumeist/sommerschule/maxexceptional.pdf). Include the odd-index cases which BK removes for its own application. In particular the maximal rank possibilities are the tori, $D_8,A_1^8$ and the six types in BK (10). Allowing twists gives these tests.

| Type | Superset of possible degrees $\ge3$ |
|---|---|
| $A_8^\pm$ | $3,4,5,6,7,8,9$ or $3,4,6,8,10,14,18$ |
| $A_2E_6$ | $E$ or $U$ |
| $A_4^2$ | $3,4,5,6,8,10,12,20$ |
| $D_4^2$ | $3,4,6,8,12,16,24$ |
| $A_2^4$ | $3,4,6,8,9,12,18,24$ |
| $D_7$ Levi and subproducts of the smaller split classical types here | $3,4,5,6,7,8,10,12$ |
| $E_6$ Levi with additional smaller factors | $E$ |
| nonmaximal rank in BK (11) | $R$ |

For example, a cycle of $j$ components of $A_2^4$ gives $L_3^\pm(q^j)$, $j\le4$, with basic factors $q^{2j}-1$ and $q^{3j}\mp1$. The displayed bound allows both signs, including 24 when $j=4$. A pair of $D_4$ components can give $ {}^3D_4(q^2)$, explaining 24 there. The nonmaximal rank list consists of $G_2F_4,A_1G_2^2,F_4,A_1A_2,B_2,A_1,A_1\times S_5$, allowing also $G_2(q^2)$ in the second case. A torus normalizer has $S=J\cup\{3,4,6\}$ for its own torus because $|W(E_8)|$ has prime divisors only $2,3,5,7$. For $A_1^8$ take every permutation partition of 8, allowing $\{3,4,6\}$ and every $d\ge3$ dividing $2j$ for any part $j$. The component group has primes at most 7. The least bound over 143 rows is $16800243/51123433$.

**The two largest subsystem tests.** For $D_8$ use all even signed partitions of 8. For $E_7A_1$ use each $E_7$ Weyl row augmented by 1 or 2, which includes the $E_7$ parabolic as well. These are connected subsystem groups, including their rational diagonal extensions. Each gives a family $\mathcal A$ of sets of torus degrees. For $q\ge3$ take ambient rows with $J$ contained in no member of $\mathcal A$, and require that the coordinate have a primitive prime for **every** $e\in J$. The largest template index is 18, so no prime can enter from a different index as explained in §23.1. The full normalizer calculation and the effect of isogenies on the exponents are given in [Appendix C, C3](Certificates.md). This gives
\[
 \sum_{\forall S\in\mathcal A,\ J\not\subseteq S} w_A
        \prod_{e\in J}(1-1/l_e).
\]
At $q=2$ use the complete list of allowed exponents from §20.1. The four results are

| Subgroup | $q\ge3$ | $q=2$ |
|---|---:|---:|
| $D_8$ | $292699549/962530842$ | $5242667126744823208/15460717971368871747$ |
| $E_7A_1$ or the parabolic | $956410328383/3149882180445$ | $1237168130166375772/4279134244044134475$ |

**Fixed and almost simple subgroups.** Include the two exotic local possibilities $5^3.\mathrm{SL}_3(5)$ and $2^{5+10}.L_5(2)$ and the Borovik subgroup $(A_5\times S_6).2$. There is no need to decide the exact list of maximal almost simple subgroups of $E_8(q)$. BK's shorter upper list cites work in preparation. To avoid needing that refinement, the computation uses the following broader alternatives.

1. In defining characteristic, [Craven, Theorem 1.1 and the paragraph following it](https://arxiv.org/pdf/2102.11096#page=8) reduces the non-$L_2$ possibilities outside the algebraic and subfield cases to $L_3^\pm(3),L_3^\pm(4),U_3(8),U_4(2),{}^2B_2(8),A_6$. For $L_2(r)$ use $r\le 2\cdot1312$ by [Craven, pp. 2 and 17, case (RK-1)](https://arxiv.org/pdf/2102.11096), also tabulated in [Burness–Thomas, Theorem 7.2](https://wrap.warwick.ac.uk/id/eprint/144971/1/WRAP-classification-almost-simple-extremely-primitive-groups-Thomas-2020.pdf#page=54). Test **all** prime powers from 4 through 2624, independently of the ambient field. For the Type V hypothesis and the combined defining-characteristic alternatives see also [Burness–Thomas, Theorems 5.1 and 7.3(i)](https://arxiv.org/pdf/2005.11553).
2. In other characteristics use the embedding list in [Litterick, Theorem 0 and Table 1.0](https://arxiv.org/pdf/1511.03356#page=6), even allowing entries ruled out by the field. Include alternating socles through degree 18 (use $18!$, and allow 1440 for $A_6$), $M_{11},M_{12},J_1,J_2,J_3,\mathrm{Th}$, the listed $L_2$ groups already included above, $L_3(3),L_3(5),L_4(3),L_4(5),U_3(3),U_3(8),U_4(2),\mathrm{Sp}_6(2),O_8^+(2),G_2(3),\mathrm{PSp}_4(5),{}^3D_4(2),{}^2F_4(2)',{}^2B_2(8),{}^2B_2(32)$. The order multiples include the outer automorphism factors, in particular 6 for $O_8^+(2)$.

All 443 supplied multiples are tested as in §20.2. The smallest finite bound is $1739045376746355153/3594825929850812147$. Thus unresolved existence of individual embeddings in these upper lists is not a remaining numerical case.

## 24. Conclusion and reproducibility

By §1 it suffices to treat the maximal subgroups of the finite nonabelian simple groups. The classification exhausts the following cases. The abelian case is in §1, the alternating case in §3 and the sporadic case in BF. For the classical groups, §§4–15 give the subspace bounds, the linear and unitary arguments and the higher ranks. Sections 16–19 supply the other irreducible stabilizers. For the exceptional groups use §8.3, the small groups of §§2 and 16, and §§20–23. In each instance a subgroup missing a listed class, order, spectrum or torus event misses all elements whose specified power has that property. Every resulting lower bound is at least $89/325$, and the Tits example prevents raising the universal constant.

The logic of the classification steps and the source identifications is given in Appendices A–C. In particular, the $E_8$ argument estimates all members of a published containing list. It requires no assertion that each entry occurs. The exact numerical checks take the identified character tables, group maps and the stated classification theorems as inputs.

### Reproduction

Run the following in this directory with assertions enabled. The recorded environment used Python 3.12.10, SymPy 1.14.0 and PyMuPDF 2.1. The suites run serially, with numerical library thread counts set to one.

```powershell
python -B verify_all.py
```

The [driver](verify_all.py) checks that optimized runs fail closed, verifies the seven CHEVIE inputs, runs the eleven programs of `reproduce.py` and both programs of `round2_check.py`, then runs the independent Weyl, root, exceptional and classical audits and the two inventory programs. Logs are in [the base manifest](logs/base.json), [the inventory manifest](logs/inventory.json), [the guard results](logs/guards.json), [the first numerical log](verification.txt) and [the second numerical log](round2-verification.txt). Each manifest records the exit status and digests of its stage programs and logs. The inventory scripts also run individually from this directory.

The archived CTblLib 1.3.11 SHA-256 is `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`. The trimmed UTF-8 text of `weyl.json` has SHA-256 `715591dc34a6eea5b383df9c35ee10fb19e3d9834b83497d9ca15fe7746e1bff`. All program inputs are included. The default input is the supplied ClassicalMaximals snapshot. To compare an external checkout with that snapshot, pass its package root to `verify_classical_inventory.py`.

### Formal scope

From this directory run [the Lean checker](verify_lean.ps1) with `.\verify_lean.ps1` to check the two files and their axiom lists. The underlying commands use the following Formal Conjectures environment.

```powershell
$area = (Get-Location).Path
$env:LEAN_NUM_THREADS = '2'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
lake env lean --version
lake env lean -j2 "$area\Reduction.lean"
lake env lean -j2 "$area\TorusBridge.lean"
```

[The Lean 4.36.0 log](lean.log) gives seven axiom reports for [Reduction.lean](Reduction.lean). Each lists exactly `propext`, `Classical.choice` and `Quot.sound`. [TorusBridge.lean](TorusBridge.lean) supplies six more axiom reports. Five have the same list and `avoid_of_power` uses just `propext` and `Quot.sound`. Lean checks the maximal-subgroup reduction, the abelian case and supporting inequalities. The classification, table identifications and numerical applications in this paper are outside the formalization.
