# Referee report on the Olson constants submission

**Recommendation · GAPS_REMAIN.** I found no counterexample, omitted isomorphism type, weakened endpoint or demonstrably invalid pruning implication in the work checked. I would withhold acceptance. The submission supplies a mixed mathematical and computational argument. Its saved logs do not certify their own execution. The evidence below separates results I reproduced, claims I checked on paper, and computations that still depend on the submitter. This decision concerns verification of this particular proof.

## 1. Statements, arithmetic and joins

I used the official file in the supplied formal-conjectures checkout, at `FormalConjectures/Arxiv/2612.03591/OlsonConstants.lean`. Its LF SHA-256 is `0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f`. The submitted original has different physical line endings. The texts are identical after newline normalization. I compared the definition block and the two universal conclusions by string equality in `lean_audit.py` and inspected the specialized wrappers separately.

* The ambient quantifier is over $G:\mathrm{Type}$ with AddCommGroup and Fintype. The threshold then quantifies over every Finset $A$ of $G$. For each $S\subseteq A$, nonemptiness of $S$ forces its sum to be nonzero. This permits $A=\varnothing$ and forbids $0\in A$. In particular, permutations of indexed terms in an auxiliary argument do not give permission to use repeated terms in $A$.
* The official hypothesis is $\sqrt{2|G|}\le |A|$ in the reals, including equality. The conclusion is the negation of freedom. Squaring is legitimate by nonnegativity. The contrapositive is $|A|^2<2n$ over the naturals. At $n=2j^2$ one must exclude size $2j$. There are 47 such orders through 4557. Replacing $2n-1$ with $2n$ in the floor square root would be wrong.
* The least size in the specification is the natural sInf over sizes $k$ at which every set of **exactly** that size fails freedom. The property holds at $n$ since the full group contains zero, and freedom passes downwards. Thus if $d$ is the largest free size, all sizes through $d$ occur and the infimum equals $d+1$. In the trivial group only the empty set is free, $d=0$ and $\mathrm{Ol}=1$. The real threshold there has no satisfying subset. The comparison group is ZMod of **the same** Fintype.card, with a weak inequality.
* The two open declarations in the specification are at lines 157 and 167. The cyclic formula and strict comparison requested here are additional conclusions. The Through79 and SharpProof declarations insert an order hypothesis. Neither is literally an unconditional universal solution. The two conditional declarations in FiniteInputs have the exact universal tails with **two** additional range-exclusion inputs. No Lean theorem supplying those two inputs for all groups was found. The submission acknowledges this in the opening section of solution.md.

### A check of the claimed stronger formula

Let $T_i=i(i+1)/2$ and $t=\lfloor\sqrt{2n-1}\rfloor=\lceil\sqrt{2n}\rceil-1$. The claimed cyclic value is $1+d_0(n)$. For $1\le n\le5$, $d_0=\lfloor n/2\rfloor$. Otherwise it is $t$ for even $n$, for $T_t\le n+1$, or for odd $n=25T_s$ with $s\ge1$. In the remaining cases it is $t-1$. The exceptional target for a **noncyclic** group of such an odd order excludes $d_0$ itself. Every ordinary target excludes $d_0+1$. In Formula/Profile, $t(t+1)<2(n+2)$ is exactly $T_t\le n+1$, and $t\equiv2\bmod5,\ T_t=n+3$ gives $t=5s+2,\ n=25T_s$. Conversely $(5s+2)^2<50T_s<(5s+3)^2$ for positive $s$. Oddness means $s\equiv1,2\bmod4$. A cyclic free witness and the indicated upper exclusion suffice by heredity, including for the strict claim.

I checked the cyclic constructions. For even $n=2m$ the paired lifts have positive quotient heights totalling $\lfloor t^2/4\rfloor<m$, with the kernel involution handled separately. When $T_t=n$ or $n+1$ the replacement of 2 by $-2$ leaves total positive weight at most $n-1$ and no way to sum to 2. At $25T_s$, the exterior heights of all five lifts sum to $m=n/5$. Only none or all can sum to zero modulo $m$. The full lift sum is $m\bmod 5m$ and the kernel terms $m,2m$ cannot cancel it. The remaining initial intervals have sum less than $n$. Independent bitset checks found 4,559 valid cyclic witnesses for consecutive orders 1 through 4,559 and verified the 372 submitted lower witnesses by coordinate sums. These checks alone give no upper bounds.

| Order | Number of types | $d_0$ | Check at the join |
|---:|---:|---:|---|
| 1 | 1 | 0 | Empty lower witness and singleton obstruction |
| 79 | 1 | 12 | Last small Lean order and a direct search |
| 80 | 5 | 12 | All five independently searched at 13 |
| 323 | 1 | 24 | Squarefree, separate proof below at 25 |
| 324 | 10 | 25 | One cover, one unconditional descent, eight anchored descents |
| 4557 | 2 | 94 | $C_{4557}$ and $C_7\times C_{651}$, target 95 |
| 4558 | — | 95 | First large order, even, target 96 |

Both ends of each interval are inclusive. For $n\ge4558$ and a set of size at most 95 one has $95^2=9025<9116$. At the first odd order $4559$, $T_{95}=4560=n+1$. Thus no odd triangular obstruction for sizes at most 95 was lost at the cut. The large argument must genuinely handle **96**. An asymptotic statement with an unspecified threshold cannot do so.

## 2. Census and attacks on the data

The standalone [independent_audit.py](independent_audit.py) uses the standard library and the submitted *data*. It imports and invokes no submission code. For $n=\prod p^a$, I generated every partition of each $a$, padded the lists of nondecreasing prime powers with leading ones, and multiplied coordinatewise. The primary decomposition theorem gives a bijection. The independent numerical check is $\sum_{n=1}^{4557}\prod_{p^a\parallel n}p_{\rm part}(a)=9964$, with the empty product at 1. Normalization matters. The order-80 presentation $[5,16]$ has coprime factors, hence is the cyclic type $[80]$. I actually searched in the supplied two-coordinate presentation as well as comparing the canonical type.

| Range | Types | Methods |
|---|---:|---|
| 1–79 | 140 | Inside the 643-row direct table |
| 80–323 | 503 | Rest of the direct table |
| 324–4557 | 9,321 | 3,473 projection, 5,737 other descent, 111 cube-dependent |
| Total | **9,964** | 4,557 cyclic and 5,407 noncyclic |

The direct table has 6 small, 41 generator-bound and 596 search rows. On the middle interval I tested coverage by order **and** exponent divisibility **and** target, enforcing group identity for the cube jobs. Multiple valid proofs of a type cause no extra census row. [The full list](evidence/all_types.jsonl) and [the aggregate checks](evidence/independent.json) record the result. The 21 stronger noncyclic exclusions, written as order and multiplicity, are $25(1),75(1),375(2),525(1),1125(5),1375(2),2275(1),2625(2),3825(3),4275(3)$. Hard-coding just the first two exceptions would be wrong outside the direct interval. I checked all ten orders.

I ran fourteen destructive tests on in-memory copies. They included deleting the sole 323 row, duplicating the trivial type, dropping a rank-four 324 type, removing the end at 4557, relaxing exclusions at 25, 338 and 375, spoiling the projection cost, removing or misassigning cubes, deleting a required descent and corrupting two witnesses. All were rejected. A separate damaged support profile on $[5,16]$ produced a deficient triple on the first trial. These are sensitivity tests. They do not turn a trial count into a proof of exhaustive traversal.

## 3. Direct search and the smaller-order premise

The decisive issue is whether an actual obstruction has a surviving path. Here is my reasoning for the pruning rules in search.cpp, rotation.hpp and frontier.hpp.

1. Write $M$ for support including the empty sum. Scherk's inequality at the uniquely represented zero gives $M(P)+M(C)-1\le M(P\sqcup C)$ for a free union. Use $f(0)=0$, $f(i)=\lfloor i^2/2\rfloor+1$ for $0<i<k$ with the unit omitted at 4 and 7, and $f(k)=n$. For the smallest deficient size $j$ with $M\le f(j)$, every $r$-subprefix has $M\le f(j)-f(j-r)$ when $r<j$, and the full prefix has $M\le f(j)$. This justifies testing a profile without assuming an unproved smaller-size conjecture. Taking the largest cut and smallest required continuation over possible $j$ only relaxes the filter. A disabled extension cannot be part of a completion when this bound applies to **every** subprefix. Branching on the last viable member in a local order keeps a branch for every viable set.
2. Flipping positions $R$ translates support and sends index sets to their symmetric differences with $R$. Thus some signed realization is free precisely when a sum has multiplicity one. For support $S$, unique set $U$ and new direction $v$, the surviving singletons are $(U\setminus(S+v))\cup((U+v)\setminus S)$. Multiplicities cannot fall on further extension. Zero and a pair of distinct opposites are impossible. A self-inverse element is one possible direction, never two. My search stored multiply represented sums and exact masks of admissible sizes.
3. Coordinate units and shears with coefficient divisible by $d_i/\gcd(d_i,d_j)$ into factor $i$ are invertible homomorphisms. A subgroup of the full automorphism group suffices. In the lexicographically minimal sorted image the first singleton and first pair are minimal in their orbits. No pair can have a smaller orbit representative than the first pair. This is weaker than requiring every pair to be minimal. I generated pair orbits independently and checked the maps against the entire addition table. The alternate triple verifier uses masks of sizes and direct compatibility with the initial anchor.
4. The rotational search distributes a cycle of length $\ell$ among $C$ cycles by repeated events at spacing $C\ell$, weighting each event by that spacing. Over a common period the discrepancy against the selected cardinality has zero drift. Start just before a selected event attaining a minimum and translate by whole blocks using the cyclic action. A nonnegative running credit then exists. Repeated occurrences count before the next fresh choice. Dropping timing restrictions when finishing can only enlarge the search. This argument requires the action on **directions**, including short cycles. Sorting all orbits as if they had equal length would not justify it.
5. The late frontier mode separately disposes of short deficient sizes. Adjoining $a=-\sigma(A)$ gives a minimal zero-sum **indexed** list. The residual bound using $k+1-r$ distinct terms applies only when $a$ does not duplicate an element of the residual set. Otherwise only the softer $k-r$ bound is automatic. The weak phase retains the possible marked element and branches over the strong extensions. Once the mark has been selected the complementary bound applies. Treating the extra term as globally distinct would be unsound. I found the distinction in the code.
6. I examined bit translations, support clipping, sign representatives, counter widths and pruning by remaining population. Coordinate shifts permute valid bits. Addition in the packed shift paths needs disjoint destination bits. The set sizes here are at most 323, the trial statistics have 64-bit storage, and timing indices and credit fit the signed arithmetic on these instances. The separate binary-factor maxima work uses basis changes fixing earlier pivots and order-preserving shears. The auxiliary maxima beyond 128 are not inputs to the universal proof.

The submitted historical CUDA driver expects a missing file named expand.cu. Its host-side width limits and splitting on overflow are inspectable. Its device-side pruning is unauditable from these files. The submission discloses this history in solution.md and supplies a CPU path for the theorem. I assigned the CUDA results no evidentiary weight.

### Independent finite checks

The standalone search excluded size 13 for $(5,16),(2,40),(4,20),(2,2,20),(2,2,2,10)$ in respectively 1,359,403, 1,497,716, 696,543, 1,121,718 and 1,231,718 trials. It also excluded 7 in $C_5^2$ and 12 in $C_5\times C_{15}$. For $C_2^r$ the subset-sum map is injective on the power set of a free set, since coincident sums give a zero-sum symmetric difference. Hence at most $r$ terms occur and a basis attains $r$. This checks every binary elementary rank through 12. The [spot tests](evidence/spots.json) also record 293 free sets, 792 prefix and cube checks, and 291 deletion checks. The latter are local tests, with no claim of exhaustive coverage.

### A different exclusion at 323

Here is an independently implemented short reduction which avoids the direct DFS. Its data are [323.json](evidence/323.json). Suppose a free 25-set exists in $C_{323}$. Project onto $C_{19}$ with kernel $C_{17}$. There are $z$ kernel terms, $T_z\le16$ by the signed grid bound, so $0\le z\le5$. Orient all other terms to rows $1,\ldots,9$ by negating the opposite rows. Mark the flipped terms. Write $n_i$ for the oriented row sizes, each at most 17 by distinctness and absence of opposite pairs. The marked sum has a unique representation.

At the marked quotient residue, a count vector $r$ has score
$$W(r)=T_z+\sum_{i=1}^9 r_i(n_i-r_i),\qquad 0\le r_i\le n_i.$$
At the marked vector $W\le16$. Indeed take the signed zero-row grid and the successive tail grids of offsets with marked offsets first. The squared Vandermonde factors on the signed labels (differences of squares) and ordinary Vandermondes on the other rows remove collisions. The indicator $1-Z^{16}$ for zero difference from the marked sum is nonzero at just the marked grid point after these factors. The grid degree minus the collision degree is $W$, so interpolation forces the inequality. At any different vector at this residue, the restricted sumset bounds in the rows and Cauchy–Davenport give at least $\min(17,W+1)$ sums. These must miss the marked sum, hence $W\le15$. It suffices at every attainable residue to find one vector of score at least 17 or two of score 16.

I enumerated all 4,955 unordered profiles, representing
$$\sum_{z=0}^5\left[\binom{33-z}{8}-9\binom{15-z}{8}\right]=45,441,486$$
ordered vectors of row sizes. Two rows of size at least 18 are impossible, so the subtraction is exact.

* The central score is $T_z+\sum\lfloor n_i^2/4\rfloor$. Each odd row allows two central counts. I computed the minimum coverage and minimum multiplicity over all subsets of the nine quotient directions. Central multiplicity alone disposed of 5,455,800 vectors.
* For $x$ even-row moves and $y$ odd-row moves, step $j$ of its kind allows zero or either sign of any row of that parity with $\lfloor n_i/2\rfloor\ge j$. Thus no count leaves its interval, and the total loss is at most $x^2+y(y+1)$ by summing squares of the numbers of moves in individual rows. Cauchy–Davenport adds the step-set sizes minus one to the central coverage up to 19. Full coverage with remaining score at least 17 disposed of another 39,977,496 vectors.
* For the remaining 11 profiles, all 8,190 permutations were processed by a 19-state dynamic program. Each row tries all counts, retaining the maximum score and number of maximizers for each residue. A lower score at the same residue can never improve a completion. Every attainable residue passed. Since $1+\cdots+24=300<323$, this also establishes $\mathrm{Ol}(C_{323})=25$.

## 4. Middle interval

### Projection and binary factors

The score argument above is one specialization of projection.md. For a general odd prime kernel of size $p$ the quotient need not be cyclic. Doubling on the kernel is bijective, so every element of $V=Q[2]$ has exactly one lift killed by two. These lifts are additive. Those lying in the free set are linearly independent over the binary field. This is why parity repairs by the removed involutions are legitimate. In the other rows negation and marking preserve distinct offsets. A tie between two maximizing count vectors forces the stronger $p-2$ bound on one of them. Prime-field restricted sums cannot simply be applied to a ring of composite order.

I recomputed all scalar exclusions in the projection table, including the discrepancy term $D$ in (10), using the strict comparison $t(2m+[v=1]-ht)-D>2p-2$, $h=n/p,\ v=|G[2]|$. The cases $v=h$, small slopes, $v=2$, $h=2v$, coprimality with 30 and the short-row correction matter. I checked the elementary odd-primary requirement of the field method, the exponent tests, the generator sum in prime-power groups, and the Hamming-ball, parity, balance and switching inequalities under their respective binary-factor hypotheses.

| Reason | Types | Reason | Types |
|---|---:|---|---:|
| Prime kernel | 1,977 | Odd field | 563 |
| Binary × field | 318 | Generators | 163 |
| Parity | 337 | Cover | 93 |
| Balance | 10 | Switch | 12 |

I also ran the submitter's separate audit_projection.py. It rejected six table corruptions, tested both parities on 2,630 rows, checked 135,781 profiles on the 17 quotient types through 12 at seven slopes and 620,402 profiles with all nonzero rows on 13 types through nine. See [the log](evidence/projection_extra.log). This is substantial testing of the underlying inequalities, separate from checking every stored numerical application.

### Descent

I checked the following dependencies against descent.md, the path records and the submitted checkers.

* A sequence of protected order-two quotient choices gives a subgroup of size $d=2^i$. It need not be elementary abelian. The selected terms realize the whole subgroup and the outside projection is a free **sequence**. Inclusive support is a multiple of $d$. Use the two endpoint cosets and the bound $d(1+2\lceil(c-i)/d\rceil)$ on the size needed for the directions. The root inequality $128(m-6)>n$ excludes protection depth seven. Protection is distinct from a raw count of involutions in the original group.
* Whenever generation might be lost, every possible proper subgroup order $h\mid N$ with $d\mid h$ must be considered. Its exponent divides $\gcd(h,E)$, so using this upper multiple is safe. The missing generator gives two disjoint translates, hence exact doubling. The smaller-order check must use the preceding budget before taking credit for the proposed loss. A conditional cube is available only at the generating, unprotected root of the specified type. It cannot be inherited by an arbitrary subgroup.
* I independently regenerated the rational preliminary support bounds through 96 and traversed 19,237 paths with 187,149 steps, 4,739 root links, 15,263 proper-group links, 231 anchored steps and 153,829 radii above one. My own elementary loss test suffices at 22,722 steps. For the other steps I checked linkage and budgets separately from the stronger analytic justification of the recorded loss. In particular a three-entry row may relax a moment bound but cannot spend extra support decrease. The independent traversal reads the earlier small-size inputs. Its count is not an independent validation of each Fourier, occupancy and restoration inequality.
* The row checks distinguish a representation from two different indexed representations. Fixed-size sums use the exception for a binary coset at size two or its complement. Stabilizer reduction divides by the subgroup size after accounting for occupied fibres. In the prefix search an exhausted computation budget allows feasibility, so it weakens exclusion. In the quotient growth step a proper double sum forces size at most half. A progression/Vosper conclusion requires a generating set containing zero. The argument for triviality of the auxiliary subgroup uses fewer holes than its size, symmetry for doubled non-self-inverse fibres and the largest fibre for the zero coset. Assuming a stabilizer trivial merely because the original set generates would be invalid.
* At 324 the cover type is $(3,3,6,6)$, the unanchored exponent-12 type is $(3,3,3,12)$ and the other eight use $(N,m,E,b)=(324,26,324,49)$. The first budgets are $322,318,310,294,277$. At 4557 both types are covered with target 95 and exponent multiple 4557. These are exact endpoint checks of the route selection.

### The first deletions

For a generating, unprotected free set put $\sigma=\sum A$. If $P$ is deleted, a proper nonempty residual sum $z$ has $\sigma-z$ outside $C(P)=S(P)\cup(\sigma+S(P))$ by complementation and freedom. Removing the two endpoints gives $M(A\setminus P)\le N+2-|C(P)|$. No assumption that all these are maximum-loss deletions is permissible.

I inspected cube.cpp and audit_cubes.cpp. Negating axes translates support, preserving difference counts $f$. On disjoint doubling the update is $2f(u)+f(u+v)+f(u-v)$. An independent triple has at most 26 nonzero differences. A failed extension requires a clique on the outside directions. Nonadjacent directions would extend the triple by two. The triple and any one member of such a clique must span the group because all other outside members are in its signed translate by the triple differences. Thus the generation test, degree deletion, actual clique test and proper coloring are necessary-condition filters. The bound of 16 terms in an index subgroup of order at most 128 is conservative. The special direction can itself occur in $A$, hence the outer clique test uses $m-1$.

For a fifth term the cutoff is $f(v)\ge65-b$ on failure. Selected axes already have overlap at least 16, enough since the jobs requiring this check have $b\ge49$. Only the special axis can be involutory. If all candidate directions overlap then they lie in the span, which justifies the rank cutoff. The replacement test uses only independent replacements and retains compatibility with the selected axes. A self-replacement must not be treated as an additional distinct term. Stabilizers act on sign classes. Taking one sibling per orbit is justified by the first differing member of the lexicographically earliest sorted image. The scalar alternate checker recomputes support and tests generation by ranks modulo the prime divisors. It avoids the optimized packed overlap arithmetic. In the latter the lane sums plus the threshold bias stay below 256 on these jobs, so there is no cross-byte carry.

## 5. The large-order argument and the numerical inputs

There are two distinct routes. The paper uses effective.md and its exact calculations, whereas formal.md describes the Lean route. I did not transfer a successful arithmetic run on the first route to the second.

The desired inclusive estimate for a free $m$-set, $m\ge96$, is $M\ge\lfloor m^2/2\rfloor+2$. As $M\le n$, this implies $m^2\le2n-3$ for odd $m$ and $m^2\le2n-4$ for even $m$. At odd group order one also needs $n\ge T_m-1$ unless the group is cyclic and $n=25T_s,\ m=5s+2$. In the ordinary odd case where the formula drops by one, a free $t$-set would violate this alternative. At an odd exceptional order the same argument on a noncyclic group excludes $t$ itself. This proves the claimed implications of the sharp theorem with the small-size calculation in §1.

I traced the proof from deletion through a lower bound on word balls, the autocorrelation moment test, a character giving a short lift, coverage of consecutive heights, restoration, and endpoint saturation. The following checks bear on the cutoff.

* The small side of the proper support is taken in the generated group. Deleting a term outside the remaining span causes exact doubling. It is unsafe to apply a generating estimate after such a deletion without the subgroup check.
* With $\xi=b/N$, Parseval gives nontrivial Fourier mass $\xi(1-\xi)$. If $a_*$ bounds the nontrivial moduli divided by $\xi$, the autocorrelation variance is at most $a_*^2\xi^3(1-\xi)$. For (12) the quadratic in $\xi$ has coefficient $a^2-1\le0$. Endpoint checks suffice. The claimed small-angle implications use $0.27-0.27^3/6>0.26$ and $3.14(1-0.27^2/6)>3.1$. The fixed-order sine bound uses a lower approximation to $\pi$ and the alternating series through the negative seventh-order term on the half interval. Equalities at height wraparound must be excluded. The short lift gives $L<q/2$.
* I wrote [fourier_independent.py](fourier_independent.py) to recompute (12)–(19) directly. It covers 19 geometric meshes, the two alternatives for the mixed sum at every cell, 313 parameter rows, 1,878 density intervals and 4,159 moment steps. I checked both the rounded and exact update for $t$. The smallest closing slack in (19) was **$1/500000$**, at the parameter tuple $(1550,1000,710,1325,500)$ in the file's units. Three altered witnesses failed. See [fourier.json](evidence/fourier.json).
* A height $j$ accommodates at most $h$ positions after orientation. With $s-a=hq'+r$, filling cheapest slots gives the sum $hT_{q'}+(q'+1)r$. A consecutive interval with two representations in every fibre cannot have width at least the quotient order in the presence of a unique sum. On restoring a term, overlapping or adjacent intervals extend it. Two separated copies cost twice the support of the interval, subject to the budget at that stage. This is the reason to preserve earlier budgets and distinguish single from double representations. The saturated small-kernel cases, especially $h=5$, must retain the cyclicity conclusion.
* In the infinite induction starting at 1000, the complement growth uses the successive levels $0.84m,3.36m,7.14m$. At $r\ge0.034m$ the displayed lower bound $200(u+2)\ge4.998m^2-336m$ gives $u\ge0.023m^2$ already at 1000 and the margin increases. The loss comparison then uses $1.175c$ between $0.75m$ and $0.95m$. The separate constants program passed. I ran the submitted alternate threshold checker through the finite induction, its eight mutations and all 386,253 kernel/rectangle cases. See [arithmetic.log](evidence/arithmetic.log).
* In Lean the key chain is Threshold.from_96 in SharpProof.lean, via sharp_96 with the small prerequisite through63, then above_4558, target_4558 and the two official conclusions plus the exact and exceptional ones. The final schedule range is 96–146 with separate treatment below 96 for the induction. ScheduleBook and the successive size-range arguments handle the later ranges. The finite schedules are proved via reflection and kernel computation. The Python certificate is not imported as a Lean axiom.

I checked the decisive exception separately. At a saturated order-five kernel, $r=(m-2)\bmod 5$. Any $r\ne0$ adds at least two in (30), incompatible with $N\le T_m-2$ and $5W_m\le N$. When $r=0$, both $T_m-3$ and $N$ are multiples of five in an interval of length one. Hence $m=5s+2$, $N=25T_s$ and $W_m=q$. Equality packs every height $1,\ldots,s$ with a full five-element row. A unique representation uses either no exterior term or all of them, since every interior fibre is covered twice. The sum of all exterior terms must therefore be nonzero, or toggling the exterior terms gives another representation. This sum is $5T_s g=qg$ for a lift $g$ of a quotient generator. It generates the kernel of order five, so $g$ has order $5q=N$. This proves cyclicity without presupposing that the extension splits.

The scalar tests verify applications of the inequalities. They cannot establish the derivation of every inequality by themselves. My manual tracing is incomplete for the full chain of normalized-lift refinements, the two-representation occupancy argument, and all the restoration and saturation cases.

## 6. Literature audit

* [Han, Liu and Zhong, v2](https://arxiv.org/pdf/2612.03591v2), Theorem 1.2 and Proposition 6.1, give the cyclic comparison and strict exceptional family only for sufficiently large orders. The numerical upper bound there is $1+\lfloor\sqrt{2n-3}\rfloor$. The exceptional congruences are 1 and 2 modulo four. Lemma 2.2 allows half-size equality only at orders 2, 4 and 6, and equality with $(h-1)/2$ at odd orders only for 1, 3, 5, 7 and 9. Full support in the latter clause is asserted for 7 and 9. Lemma 2.8 uses two nonempty sets and the actual stabilizer of their sum.
* [Liu, v2](https://arxiv.org/pdf/2610.38373v2), equation (2.4) and Appendix A, gives the multi-summand Kneser estimate and discusses the explicit size 185. Inclusive support is one larger than the nonempty support of a free set. The paper does not supply the present cutoff 96. Neither cited paper can simply be invoked at order 4558.
* [Balandraud, Girard, Griffiths and Hamidoune, §3](https://arxiv.org/pdf/1112.1929v1) gives the needed versions of Hamidoune–Plagne and the restricted sumset result. For the former use a generating subset containing zero, of size at most half, in a finite abelian group. The conclusion uses $|A+H|<\min(|G|,|A|+|H|)$ and a progression or Vosper image. For $1\le k<|A|$ the restricted-sum lower bound is $|A|$ except for the elementary binary coset at $k=2$ or $|A|-2$, where it is $|A|-1$. A uniform loss of one is safe, and the exception cannot lower an interior sumset in odd order.
* [Alon, Theorems 1.1 and 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf) concern finite nonempty grids **over a field** and the top-degree coefficient. The signed-grid argument uses odd characteristic for distinct squares up to sign, and the prime-kernel restricted-sum argument uses a prime field. The shifted-grid step preserves the homogeneous part by replacing monic vanishing polynomials. The submission gives the required Cauchy–Davenport and restricted prime-field estimates in projection.md §3 and a unique-zero sumset proof in solution.md. I found no further step importing a numeric cutoff from Olson, Savchev–Chen or Gao–Geroldinger.

The cited formulations and constants checked above agree with the sources. This finding is limited to those citations. It does not validate every new lemma downstream.

## 7. Lean kernel evidence

I inventoried 532 Lean files. The official reference copy contains the two open goals with sorry, and lean_probe.lean is diagnostic. Neither is imported by the 530 proof modules. I found no sorry, admit, native_decide, new axiom, unsafe declaration, external implementation, skip-kernel setting or custom elaborator in the proof corpus. Imports resolve to earlier modules, Mathlib modules or FormalConjecturesUtil. The use of decide +kernel is consistent with kernel reduction. The declaration manifest, import graph, LF hashes and all recorded names and axiom sets are in [lean_inventory.json](lean_inventory.json).

The Lean version in the archive is 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The Mathlib revision is fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both match the local tools. The formal-conjectures revisions differ, with 007eaf78b9782af4e1ad81bdf5b5bdc978b23422 in the archive and d3dbc6f0a6e87ee69238d653b045db30ca5a6c63 locally. The actual official statement digest matches.

| Axiom dependencies in the submitted log | Reports |
|---|---:|
| propext, Classical.choice, Quot.sound | 1,630 |
| propext alone | 465 |
| propext and Quot.sound | 104 |
| none | 75 |
| **Total** | **2,274** |

All four Through79, all seven SharpProof and all four FiniteInputs reports in the archive have the exact standard triple. A theorem using fewer standard axioms is harmless. The archive says at lines 6–7 that it combines a previous build with individual runs. Hashing the sources and parsing these lines tests consistency, with no guarantee that the submitted log was generated by the submitted sources. A conditional theorem also has no custom axiom just because it takes an unproved proposition as an explicit argument.

I ran Lean in the supplied formal-conjectures project with **lake env lean -j2**, a separate LEAN_PATH for the audit, and outputs in this workspace. The unchanged Partial.lean produced 22 reports in [partial.log](partial.log). For further checking I grouped source bodies in topological order. This retains the proofs and axiom commands but changes import boundaries, private-name prefixes and available declarations. [The runner](lean_audit.py) also supports a literal module-by-module build. The batched run is not evidence that every original file compiles separately. In the first batch, the linter flagged the existential with an implication in SignedGrid's decode_row. The chosen witness outside the set is arbitrary, and the subsequent use supplies membership explicitly. I found no logical defect there. The submitter's orbit_tables.py regenerated exactly 41 Lean search guides, including 29 segmented checks. Regenerating guides does not prove the reflected Boolean tests.

### Patch

The submitted verify_lean.py uses an absolute Linux checkout path and compares raw hashes against LF sources, which fails with the supplied CRLF checkout. I placed a clean portable copy in [patched](patched/) and recorded [the diff](portable_checker.diff). The checker can select the checkout with FORMAL_CONJECTURES, reads UTF-8 explicitly and normalizes CRLF to LF before hashing. It still uses the pinned digest. All Lean texts were verified unchanged modulo newlines. On the patched copy I reran the archive audit, the inventory including ten join mutations, the infinite-induction margin tests and projection regeneration. A disposable CRLF control passed and a weakened threshold comparison failed. See [patch_test.log](evidence/patch_test.log). This is a portability correction only.

## 8. Replay evidence and adversarial controls

I built the C++ programs on the local WSL distribution with GCC 13.3. All audit computations were restricted to two logical execution slots, one Windows affinity bit and one WSL CPU, with the requested numerical-library limits of 2 and Lean -j2. I used no GPU. The original candidate and official checkout were inputs. Audit outputs, temporary compilation products and source copies are under this directory.

* The alternate triple implementation passed **all 247 groups through order 128**, using 92,408 anchors and 1,119,511,434 extension tests. The witness controls detected 481 false exclusions. The decisive small-group prerequisite therefore has a fresh replay. See [small.log](evidence/small.log).
* The native and scalar builds passed the 76 small upper exclusions, rejected 304 deliberately false exclusions and four bad profiles, then passed 548 frontier decisions with 240 witnesses and six damaged profiles. The separate C++ growth calculation through 1,000 matched the recorded digest. The binary auxiliary search reproduced 18 records exactly. See [engines.log](evidence/engines.log).
* My [prime-pair generalization](prime_pairs.py) of the §3 argument gave successful exclusions at 133, 143, 169, 187, 221, 247, 289, 319 and 323. See [prime_pairs.json](evidence/prime_pairs.json). For 323 the reverse orientation, with kernel 19, is inconclusive. When $z=1$ and all eight row sizes equal 3, the best score at residue zero is only 17. The successful orientation has kernel 17. An inconclusive profile does not exhibit a free set.
* I also applied the same tests to cyclic composite quotients. The order-two row of size $b$ contributes $T_{b-1}$ when present. In that case either parity can be realized under the conditions of projection.md, so work modulo the order-two subgroup. For a zero row alone no such reduction is made. For every possible index of the stabilizer of the sum of the central sets and the move sets I used the minimum projected cardinalities over all choices of directions. Kneser in that quotient adds cardinalities minus one, plus one at the end. Only full coverage for every possible index suffices. A search cap or a failed sufficient inequality contributes no proof. This extra test is restricted to groups admitting the indicated cyclic quotient with a prime kernel.
* I isolated the complete submitted arithmetic subproblems at 324, 338, 375, 525, 1125, 1375, 2275, 2625, 3825, 4275, 4418 and 4557 with [boundary_descent.py](boundary_descent.py). All twelve passed, including their subgroup calls. [The log](evidence/boundary_descent.log) records 194 path visits, 1,614 steps, 1,241 higher-radius steps and 165 proper-group links across the separate runs. These figures can include overlapping dependencies. They include the 41-step endpoint at 4557, the exact-square case $94^2=2\cdot4418$, and all eight exceptional orders above the direct interval. I separately replayed the required cube stages at 324, 338 and 375.
* I deliberately made the cyclic order-80 receipt claim a single trial and transferred 919,144 trials to order 79. The total remained 2,294,218,642,861. Both inventory.direct and independent.validate accepted the altered receipts. Fresh recompilation and strict comparison gave 343,177 trials at cyclic 79 and 919,145 at cyclic 80, exactly the original counts. See [the mutation result](evidence/tamper.log). The metadata programs explicitly limit their remit. This test demonstrates why a collection of positive counters is insufficient evidence of a negative search. It does not show that any original count was false.

### Scope of the direct checks

Fresh runs of the submitted search.cpp, with all three production policies exercised, reproduced **97 of 596** original search rows and **74,571,170,350 trials** exactly. This includes all five order-80 groups, cyclic 162, 200 and 242, the cyclic square threshold at 288 with 34,391,700,318 trials, and the frontier runs at 319 and 323. The latter gave 3,125,827,921 trials at size 25, in agreement with the independent order-323 proof. The raw outputs are [replay_rows.jsonl](evidence/replay_rows.jsonl) and [additional_rows.jsonl](evidence/additional_rows.jsonl).

I then combined the through-128 alternate search, fresh direct decisions, generator bounds, the general projection tests applied below 324, and the additional marked-count arguments. [alternate_routes.py](alternate_routes.py) records just one route per type in [alternate_routes.json](evidence/alternate_routes.json). This covers the required upper exclusions for **501 of 643 types**, including all through order 194. The 97 and 501 counts overlap. The latter depends on the validity of the mathematical projection arguments. It is not a count of recompiled production rows.

**142 types at 48 orders remain outside these fresh direct or substitute checks**, starting with $C_{195}$. Together they account for 1,760,173,812,445 of the reported trials. For example the submitted count for $C_2\times C_{160}$ is 106,585,363,222. I found no failure in its indexing or target. I have no independent exhaustive result for that type. The list under “unresolved” is an audit coverage list, not a list of counterexamples. This alone is enough to prevent my certifying every finite upper exclusion.

## 9. Reproducibility

The paths below are relative to the audit directory. I used a fresh local build directory, left the submitted sources alone and kept the official project as the Lean working directory. The mirror contains a line-ending-normalized copy of the sources and unchanged gzip data. The three numerical search controls must be distinguished from the independent code described in §§2–3.

| Entry point | Purpose |
|---|---|
| `python -B independent_audit.py --spots` | Census, witnesses, projection, graph checks, mutations, order-80 searches, C323 proof and local tests |
| `python -B fourier_independent.py` | Independent exact rational Fourier and mesh checks |
| `python -B prime_pairs.py` and `python -B cyclic_quotients.py` | Additional prime-kernel exclusions, with inconclusive outcomes retained |
| `python -B lean_audit.py --static` | Source, statement, import and submitted-report inventory |
| `python -Bu lean_audit.py --literal` | Original proof modules individually, with lake env lean -j2 and outputs in literal |
| `python -Bu lean_audit.py` | The separate batched cross-check, with outputs in lean |
| `python -B prepare_patch.py` | Regenerate the patched copy, rerun checkers and corrupt a temporary inequality |
| `python -Bu run_arithmetic.py` and `python -Bu boundary_descent.py` | Submitted alternate arithmetic checker and isolated endpoint replays |
| `bash run_finite.sh` | Build production, triple and alternate cube executables in WSL and run the selected production rows |
| `python3 -Bu check_small.py` and `python3 -Bu check_engines.py` | Alternate small-group replay and scalar/native cross-checks in WSL |
| `python3 -Bu check_anchors.py` | Resume the alternate cube enumerations, with one record per completed stage |
| `python -B alternate_routes.py` and `python3 -Bu additional_direct.py` | Select supplementary routes, run extra WSL rows and regenerate the route inventory. The optional --all switch requests all missing production rows |
| `python -B receipt_tamper.py` and `python -B snapshot.py` | Counter corruption test and audit evidence inventory |

Use the four numerical thread limits of 2, keep assertions enabled, and run the WSL commands under taskset -c 1. The compiler wrapper for this local machine is in gcc-local. For a clean rerun use fresh output locations, since some of the helpers deliberately append or resume. The [evidence inventory](evidence/run_status.json) includes hashes of the input data and critical checker sources. A partial log is **never** a successful Lean exit.

## 10. Decision and limits of the evidence

The categorical verdict is **GAPS_REMAIN**. My reasons are independent.

1. I do not have a fresh, successful, original-module kernel build of both endpoint theorems. The positive results for Partial and the batched proof through 47 establish a real subset of the claimed formal evidence. A stitched earlier log is insufficient to certify the remaining kernel work.
2. The independent and supplementary routes leave the 142 direct types identified in §8. There is no short, independently verifiable exhaustive-search transcript for them in orders.jsonl. Either completing a defensible exhaustive replay or supplying another rigorous upper-bound argument would close this part of the audit.
3. Verification of the middle interval requires a successful arithmetic check **and** every relevant group-specific initial deletion result. The independent census, budget graph, isolated replays and projection arithmetic do not alone prove all of that. The exact computation status is in [run_status.json](evidence/run_status.json).
4. My manual audit does not close every new analytic and occupancy refinement. Absence of an identified bad pruning rule is weaker than a complete proof of those refinements.

There is no established fatal mathematical flaw, no known counterexample from these tests, and no missing group in the data. The only fix made to the submission was the portability change. The negative verdict means the requested independent verification is incomplete. It does not assert that the conjectures or the candidate solution are false.






