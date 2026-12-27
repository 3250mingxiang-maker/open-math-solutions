# Supplementary arguments and witness verification

[Main proof](solution.md)

## 1. Uniform finiteness with varying primes

[The fixed-prime result of Burness–Gerhardt–Guralnick, Corollary 11](https://arxiv.org/pdf/2108.06592) allows an exceptional set depending on both primes. Together the following two arguments remove that dependence. They are independent of the type A construction in §4.1.

1. **Bounded rank, growing field.** [The extension and counting argument](bounded_rank.md) gives failure probability \(O((1+\log Q)/\sqrt Q)\) for two independent uniform Sylows at arbitrary primes away from the defining prime. The constant depends only on the absolute type. Here \(Q\) is the field size, or its square root for Suzuki and Ree. For a given base group and pair, choose arbitrarily large extensions in which the original Sylows remain Sylows by congruences of group orders. [Burness–Gerhardt–Guralnick, Corollary 11](https://arxiv.org/pdf/2108.06592) now applies with those particular primes fixed. Success in the extensions makes a bounded-degree determinant in a single conjugator nonzero. This transfers a representation-theoretic condition to almost every base-field conjugator. By [Larsen–Pink, Theorem 0.6](https://people.math.ethz.ch/~pink/ftp/LP5.pdf), the residual large proper subgroups are between the derived and full fixed groups of another Frobenius map. The note proves the necessary nesting and counts their conjugates. A strict dimension inequality follows because the successful extension conjugators cannot all belong to the same centralizer double coset, as their generated groups have unbounded orders.
2. **Growing rank, arbitrary field.** [The large-dimension argument](large_rank.md) treats every classical family in natural dimension \(n\ge96\). For a maximal subgroup \(M\) let \(f_M(P)\) be the probability of a random conjugate of a Sylow \(P\) lying in \(M\). Counting Sylows in \(M\) bounds \([G:M]f_M(P)\) by \(|N_G(P)|/|P|\). A fixed point ratio estimate on just one element bounds the other factor of \(f_M(P)\) in \([G:M] f_M(P)^2\). Cauchy–Schwarz then handles distinct primes. Common invariant spaces require a separate count. In the binary half-dimension case the first moment of the number of common fixed lines is too large, so the proof uses ordered independent frames of lengths one through three.

To combine the two arguments, suppose infinitely many pairwise nonisomorphic simple groups fail. Cyclic simple groups are immediate. By the classification of finite simple groups and [Burness–Guralnick, Corollary 2 and Remark 1](https://arxiv.org/pdf/2204.04311), we can keep only Lie type groups with both primes odd and different from the defining prime. The dimension bound leaves only bounded rank, since all exceptional types also have bounded rank. Pass to a single absolute type with field size tending to infinity. The first argument gives failure probability strictly below one eventually, a contradiction. This deduction uses the cited external theorems. In particular the bounded-degree constants have not been evaluated, so there is **no numerical global order cutoff** here.

## 2. Permutation and binary certificates

### 2.1. Witnesses in 174 models

The replay of `grid.jsonl` checked **3,014 unordered prime pairs in 174 group models**, with no missing pairs. Of these, 909 pairs had equal primes. There were 1,622 pairs of odd primes both different from the field characteristic, including 615 equal pairs. Isomorphic groups in different representations are counted as separate models. The ranges are by family and field size.

Each entry below uses all prime powers \(q\) up to the indicated bound, excluding nonsimple parameters, except where a specific list is given.

| Projective family | Dimensions and field bounds | Models |
|---|---|---:|
| Special linear | \(2\le n\le12\), bounds in order \(257,49,16,8,5,4,3,3,2,2,2\) | 122 |
| Special unitary | \(3\le n\le7\), bounds \(17,5,3,2,2\) | 18 |
| Symplectic | \(n=4,6,8,10,12\), bounds \(16,5,3,2,2\) | 17 |
| Odd orthogonal | \((n,q)=(7,3),(7,5),(9,3)\) | 3 |
| Even orthogonal, each sign | \(n=8,10,12\), bounds \(4,3,2\) | 12 |
| Suzuki | \(q=8,32\) | 2 |

The largest order was \(6441762292785762141878919881400879415296000\) for \(\mathrm{PSL}_{12}(2)\).

**How acceptance works.** `models.py` constructs fields as polynomial quotient rings, checking every nonzero residue for invertibility. It constructs projective actions by elementary matrices, symplectic or unitary transvections, commutators of orthogonal reflections, and the Suzuki ovoid matrices in [Downs–Jones, §2](https://arxiv.org/pdf/1404.5470). In the orthogonal cases squaring a product of two involutory reflections gives their commutator. All permutations are checked to be bijections. The large-model certificates use the standard matrix descriptions and order formulas of the named groups. They do not independently prove the classification or simplicity theorems for those groups.

`explore.py` samples words and extracts prime-power parts by taking powers. The stored word indices and seeds allow replay without rerunning the search. In 2,860 cases the two sides were cyclic. In 33 cases one or both sides used multiple commuting prime-power elements, so the side is still a group of prime-power order. In the other 121, for the repeated defining prime in a linear group, the listed elementary matrices split into upper unitriangular generators and the last-to-first root subgroup, which is lower unitriangular.

Every positive result requires an exact orbit calculation. Given \(H=\langle S\rangle\) on a finite set, breadth-first traversal gives the orbit of a base point \(b\) and words \(t_x\) with \(t_x b=x\). The permutations \(t_{g x}^{-1}g t_x\) belong to \(H_b\). Using only a sample of these as generators for the next level can only **decrease** the resulting lower bound. Inductively, the product of the orbit lengths divides \(|H|\). The replay requires that product to equal the known ambient order, recomputes the orders of the side generators and their commutation, and checks complete coverage of the prime pairs. `audit.py` also refactors all ambient orders by trial division. No statistical inference enters a successful witness.

### 2.2. Exhaustive check on 23 small models

`enumerate_small.py` uses the same input permutations and a different, exhaustive subgroup calculation. It enumerates the group, computes every nonidentity conjugacy class and checks that it generates the full group. This proves simplicity of the actual permutation groups directly. For each prime it constructs a Sylow subgroup by adjoining normalizing elements whose \(p\)-th powers are in the current subgroup, checking each order increase and the final order. It enumerates all conjugates and checks the normalizer index.

Fix one Sylow of the first prime. By conjugacy this loses no generality. The normalizer of the first subgroup partitions the possible second subgroups into orbits on which the generated order is constant. The program computes the closure for one representative of each orbit. It can stop as soon as the closure exceeds \(|G|/\ell\), where \(\ell\) is the largest prime divisor of \(|G|\). Indeed every proper subgroup has a faithful coset action in a simple group, so its index \(d\) satisfies \(|G|\mid d!\), hence \(d\ge\ell\). The Lean lemma `prime_le_index` proves this bound.

The 23 models are \(\mathrm{PSL}_2(q)\) for prime powers \(4\le q\le32\), together with \(\mathrm{PSL}_3(3),\mathrm{PSU}_3(3),\mathrm{PSL}_3(4),\mathrm{PSL}_4(2),\mathrm{PSp}_4(3),\mathrm{PSU}_4(2)\) and \(\mathrm{Sz}(8)\). Across 195 prime pairs, 3,235 normalizer orbits represent 64,001 fixed-first choices, of which 59,032 generated. The two smallest fractions for equal and distinct primes both occurred in \(\mathrm{PSL}_4(2)\).

| Pair | Generated subgroup order and number of second Sylows | Success |
|---|---|---:|
| \((5,5)\) | \(5\mapsto1,\ 60\mapsto20,\ 360\mapsto75,\ 2520\mapsto180,\ 20160\mapsto60\) | \(60/336=5/28\) |
| \((3,5)\) | \(180\mapsto12,\ 360\mapsto36,\ 2520\mapsto180,\ 20160\mapsto108\) | \(108/336=9/28\) |

In particular many failed choices can coexist with a valid witness. Full distributions are in `counts.jsonl`.

### 2.3. Higher ranks over the binary field

The binary search covers every odd-prime pair for \(\mathrm{Sp}_{2m}(2)\) in ranks \(7\le m\le40\), beyond the range of the projective permutation grid. The search produced **40,411 certificates** in 34 additional groups, including 1,446 equal-prime cases. In 13,331 cases both multiplicative orders for 4 are strictly between \(m/2\) and \(m\), a range outside several of the supplementary constructions. The largest representation has dimension 80. Pairs involving 2 are covered by [the published reduction](solution.md).

For the two signs of \(\Omega_{2m}^\pm(2)\) in ranks \(8\le m\le32\) there are **33,036 further odd-prime certificates** in 50 groups. There are 16,190 for plus type, 16,846 for minus type, and 1,624 equal-prime cases across both signs.

[The binary-matrix verification note](large_search.md) gives the inference behind these witnesses. Each certificate specifies elements of the two prime orders and at most eight short words. The verifier checks a large irreducible polynomial factor, a primitive divisor condition, irreducibility of the joint action and exclusion of extension fields including semilinear action. For the symplectic groups it rules out a common quadratic refinement. For the orthogonal groups it verifies preservation of a common refinement of exactly the requested sign. [Guralnick–Malle, Theorem 2.2](https://arxiv.org/pdf/1005.3756) then implies generation. These **73,447** cases depend on that external subgroup theorem. They are disjoint from the 3,014 permutation cases, giving **76,461 model–prime-pair cases in 258 models**. The exhaustive counts in §2.2 are a subset of the permutation cases.

## 3. General generation criteria

In `Partial.lean` write \(a_p(H)\) for the number of Sylow \(p\)-subgroups of \(G\) contained in \(H\), and \(n_p=a_p(G)\). If \(a_p(H)>0\), restriction and inclusion give a bijection with the Sylow \(p\)-subgroups of \(H\).

**Covering criterion.** For any finite collection \(\mathcal M\) covering the proper subgroups by containment, a sufficient condition is
\[
 \sum_{M\in\mathcal M} a_p(M)a_r(M)<n_p n_r.
\]
Each nongenerating pair lies in one of the indicated rectangles. Cauchy–Schwarz implies that it suffices to check \(\sum_M a_t(M)^2<n_t^2\) separately for \(t=p,r\). This criterion can overcount pairs lying in several overgroups.

**Congruence criterion.** On a finite poset with top, suppose \(f:T\to Y\) has all proper lower-section counts \(\#\{x:f(x)\le y\}\) divisible by \(d\), but \(d\nmid |T|\). Then \(f\) takes the value top. Inductively subtract smaller fibers to see that each proper fiber has size divisible by \(d\). Apply this to the join map on Sylow pairs, giving local counts \(a_p(H)a_r(H)\). For equal primes omit the diagonal, giving \(a_p(H)(a_p(H)-1)\). This proof needs no list of maximal subgroups.

**Order 60.** The Lean proof uses the faithful-index bound, Sylow congruences and transfer. A proper subgroup has order at most 12. The number of Sylow 2-subgroups is 5, since it divides 15, is at least 5, and 15 would give a self-normalizing abelian Sylow of order 4, impossible by transfer and simplicity. The number of Sylow 3-subgroups is 10 by the index bound, divisibility by 20 and congruence modulo 3. There are at least five Sylow 5-subgroups. For proper \(H\) the possible \(a_2,a_3,a_5\) lie respectively in \(\{0,1,3\},\{0,1,4\},\{0,1\}\). For \((2,2)\) use the off-diagonal criterion modulo 3, with global count 20. For \((3,3)\) use modulo 4, with global count 90. For \((2,3)\) the local product is divisible by 4, since if both occur and \(a_3=1\), the subgroup would lie in a 3-Sylow normalizer of order 6 but have order divisible by 12. The global product is 50. Distinct 5-Sylows cannot both lie in a proper subgroup, and neither can a 5-Sylow together with a 2- or 3-Sylow, by the order bound. This proves all pairs without identifying the group with an alternating group.

For a commutative simple group, a nontrivial Sylow is normal and must be top. `Partial.lean` proves this separately. `Products.lean` verifies the descent of an odd factorization count under an involution, an overgroup exclusion criterion for prime-power subgroups, and the special case where a prime is missing from every maximal overgroup of the product. `Transport.lean` proves the multiplicity inequalities used below.

## 4. Additional constructions

### 4.1. General linear and unitary groups

[The detailed type A argument](type_A.md) gives an affirmative argument for all simple \(\mathrm{PSL}_n(q)\) and \(\mathrm{PSU}_n(q)\). It includes the exceptional parameters handled by the grid. The key lemma states that when \(x,y\) are semisimple of determinant one, no eigenvalue of either has multiplicity above \(n/2\), and one factor has at least three distinct eigenvalues, the number of factorizations of **each** regular semisimple determinant-one target into elements of the two full isometry-group classes is prime to the defining characteristic.

The mechanism is an integral triangular expansion in characters induced from Steinberg characters of blocks. If \(b_{ij}\) distributes eigenvalue multiplicity \(m_i\) among columns of sizes \(c_j\), the verified bound is
\[
 n\left(\sum_i \binom{m_i}{2}-\sum_{ij}\binom{b_{ij}}2\right)
 \le \max_i m_i\left(\binom n2-\sum_j\binom{c_j}{2}\right).
\]
When there are at least two columns it is strict for nonuniform positive row sizes. It separates the Steinberg twists from all other terms of the class multiplication formula. For generation one still needs a suitable target and a proof excluding its maximal overgroups. The detailed argument treats those steps separately, including the prime-dimensional semilinear case.

As a check distinct from the Sylow search, `class_products.py` counted the class products in \(\mathrm{SL}_3(3),\mathrm{SL}_4(2),\mathrm{SU}_3(3),\mathrm{SU}_3(4),\mathrm{SU}_4(2)\). For these five groups the center of the special group is trivial and the full group is its product with the scalar group. Thus full-group classes within the special group are exactly special-group classes. For semisimple elements the \(q\)-valuation of the centralizer order is \(\sum_i\binom{m_i}2\), distinguishing all needed multiplicity patterns in dimensions 3 and 4. The program fixes one representative \(z\) per regular semisimple class and looks up the class of \(x^{-1}z\) for every eligible \(x\). All **2,111 ordered class triples** satisfying the half-multiplicity lemma had a count prime to the characteristic. Of eight excluded triples with both factors of type \((2,2)\), six had zero count. So this exception has mathematical force.

### 4.2. Additional classical ranges

[Further classical groups](other_classical.md) gives the following partial results for odd primes away from the field characteristic. Write \(k=\operatorname{ord}_r(q^2)\le h=\operatorname{ord}_s(q^2)\) after ordering the primes by these quantities.

* In \(\mathrm{Sp}_{2m}(q)\) with \(q\) even, the argument covers \(3k\le m\), \(2k=m\), and also \(2k<m<3k\) provided \(m\bmod h\le k\). The odd count in the general linear group descends through the inverse-transpose involution. An auxiliary commuting element is used to escape orthogonal and extension subgroups.
* For \(\mathrm{PSp}_{2m}(q)\) in odd characteristic and \(\mathrm{P}\Omega^+_{2m}(q)\) in either characteristic, the split-space construction covers a range where the two primes occur in \(\mathrm{SL}_m(q)\) and one has even multiplicative order for \(q\). Precise dimension conditions are in §3 of that note.
* For symplectic and orthogonal groups of rank \(m\ge13\), §4 covers the case \(k=h=m\) by choosing a semisimple product with a long irreducible block and using [Guralnick–Malle, Theorem 2.2](https://arxiv.org/pdf/1005.3756).
* The unitary construction in §5 uses restriction of scalars. In combination with §§2 and 3 it covers all symplectic pairs with \(k,h\le m/2\) in every rank \(m\ge6\), in either characteristic.

For instance, when \(m/2<k,h<m\) the fixed-space construction has no room for an additional full \(r\)-block in the fixed space, and the regular-class argument of §4 of that note no longer applies in general. The main proof uses independent probability and counting arguments for this reason.
