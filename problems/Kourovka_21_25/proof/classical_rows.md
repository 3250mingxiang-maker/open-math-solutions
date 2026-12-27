# Classical maximal subgroups used in the estimates

This appendix supplies the row data for [the low-dimensional proof](low_rank.md) and an independent check on [the split eight-dimensional argument](d4plus.md). Write \(q=p^f\) and \(z=(2,q-1)\). All class counts in §§2–5 are in the **matrix group** \(X\), before any fusion by outer automorphisms. Each count is one unless a multiplicity is specified. Each order is a covering order.

## 1. Classification, conventions and sources

The classification input is [Bray, Holt and Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional Finite Classical Groups*, Theorem 2.1.1 and Chapter 8](https://doi.org/10.1017/CBO9781139192576) (BHRD). For split dimension eight see [Holt and Roney-Dougal, §11](https://doi.org/10.1112/S1461157009000035), which discusses the separate classification by [Kleidman](https://doi.org/10.1016/0021-8693%2887%2990042-1). The distinction between the natural acting group and its extensions is explicit in [Kleidman–Liebeck, Theorems 1.2.1–1.2.2](https://assets.cambridge.org/97805213/59498/excerpt/9780521359498_excerpt.pdf#page=4). We use the implementation by Hauck, Horn, Pfersdorff, Seeger and Siccha, [ClassicalMaximals 1.4, manual §3.1](https://gap-packages.github.io/ClassicalMaximals/doc/chap3_mj.html), with its [source tree](sources/ClassicalMaximals-1.4.zip) and [row verifier](verify_bhrd_atlas.py). The classification is a theorem input. The program checks its use in the estimates.

The types `S`, `O`, `O+` and `O-` give \(X=\mathrm{Sp},\Omega,\Omega^+,\Omega^-\), respectively. In the GAP notation `GO` is the full group of isometries. Similitudes can multiply the form by a nonzero scalar. In even characteristic the orthogonal form is quadratic and `SO` equals `GO`, with \(\Omega\) the Dickson kernel in the even degrees at issue. The kernel of \(X\to G\) in the symplectic and split degree-eight cases has order \(z\). The other two cases have trivial kernel, since \((4,q^4+1)=(2,q-1)\) in minus degree eight. In particular the universal spin cover is unnecessary for counting these subgroups.

For minus type we fix the form of `Omega(-1,n,q)`. As explained in [the manual, §3.2-7](https://gap-packages.github.io/ClassicalMaximals/doc/chap3_mj.html), GAP may choose a different matrix of the same form type for `SO(-1,n,q)`. The conjugating elements in the dispatcher refer to the former form. The order functions depend only on the dimension, sign and field. We make no identification of the two matrix realizations without change of basis.

Every maximal subgroup of the perfect group \(X\) contains its center \(Z\). Otherwise \(X=MZ\) would imply \(X'\le M\). Inverse image gives a bijection on maximal classes with \(G=X/Z\), preserves index and multiplies **both** orders by \(|Z|\). A Sylow subgroup at an odd prime has a unique lift of the same order inside its inverse image, since that inverse image is the product of a Sylow subgroup and the central kernel. Thus all probabilities are unchanged.

The dispatch is in [`gap/ClassicalMaximals.gi`, tag v1.4](https://github.com/gap-packages/ClassicalMaximals/blob/v1.4/gap/ClassicalMaximals.gi). Use the default `all = true`, `novelties = false` and no larger normalizer. One call of `ConjugatesInGeneralGroup` or `ConjugateSubgroupOmega` with last argument \(c\) yields \(c\) rows. An enumerated list of \(j\) independent conjugators in `ConjugatesBySubsetsOfGenerators` gives \(2^j\) rows. Distinct lattice constituents are counted before those multipliers. These instructions occur at lines 66–71 and 3516–3573. The package implements a separate novelty option only for \(\mathcal C_9\). For geometry we read the ordinary dispatch itself. No conclusion about geometric novelties is drawn from an empty novelty query.

More explicitly, if \(G\lhd A\) and \(K\) is maximal in \(A\) with \(K\cap G\) nonmaximal in \(G\), every pair in that intersection is already counted in a maximal of \(G\). This also applies when the extra automorphism interchanges two overgroups. For example an even-characteristic symplectic Borel in dimension four stabilizes a full flag and lies in each corresponding parabolic. The split degree-eight dispatcher omits the monomial case at \(q=p\equiv\pm3\bmod8\) and the paired halves at \(q=3\), labelling these as novelties in the comments on BHRD Table 8.50, lines 3701–3703 and 3737–3739. Conversely, a graph automorphism relating two **ordinary** classes does not allow us to delete either of them. This explains the need for `all = true`.

## 2. Common geometric rows

The formulas below apply at the thresholds of [the estimates](low_rank.md). The verifier also checks the exceptions below those thresholds, where generation uses direct witnesses.

* For \(X=\mathrm{Sp}_{2m}(q)\), \(m=2,3\), take the \(m\) totally isotropic actions and, for \(m=3\), the nondegenerate plane action. Add \(\mathrm{Sp}_2(q)\wr S_m\) of order \(m!(q^3-q)^m\) and the prime extension normalizer of order \(m q^m(q^{2m}-1)\). For odd \(q\) add the paired halves and unitary types of orders \(2|\mathrm{GL}_m(q)|,2|\mathrm{GU}_m(q)|\), where GU is the isometry group. At \(m=3\) and odd \(q\) the tensor type costs \(|\mathrm{Sp}_2(q)||O_3(q)|/2=(q^3-q)^2\). For even \(q\) add the two \(O_{2m}^\pm(q)\) stabilizers of quadratic refinements. See lines 2586–2798, 3366–3478. In particular the extension degree in dimension six is **three**.
* For each prime \(b\mid f\) set \(u=p^{f/b}\). In symplectic type the number of classes and the order multiplier over \(\mathrm{Sp}_{2m}(u)\) both equal \((2,b,q-1)\). For \(\Omega_7(q)\) at odd \(q\), \(b=2\) gives two classes of \(\mathrm{SO}_7(u)\), and odd \(b\) gives one of \(\Omega_7(u)\). For \(\Omega_8^\epsilon(q)\) and odd \(b\) there is one of \(\Omega_8^\epsilon(u)\). Quadratic extension of either orthogonal sign in dimension eight yields plus type. In the plus ambient group the two smaller signs \(+,-\) have respectively \(z^2,z\) classes, with orders \(z^2|\Omega_8^+(u)|,z|\Omega_8^-(u)|\). See lines 2691–2720, 3952–4026 and `SubfieldMatrixGroups.gi`, lines 298–449.
* For \(\Omega_7(q)\) take the three singular actions and two nondegenerate classes for each of dimensions \(1,2,3\), allowing perpendicular spaces. For \(\Omega_8^-(q)\) take singular dimensions \(1,2,3\), both signs in nondegenerate dimension two, and one complementary \(4^+,4^-\) pair. For \(\Omega_8^+(q)\) take singular dimensions \(1,2,4,4\) and both signs in nondegenerate dimension two. The two maximal totally singular families are separate. For **both signs** in dimension eight at odd \(q\) add two classes each in dimensions one and three, distinguished by discriminant. At even \(q\) replace these odd-dimensional actions by one nonsingular-line action, with stabilizer \(\mathrm{Sp}_6(q)\). See lines 3575–3660. Counting all invariant subspaces by dimension already includes every sign and every splitting in these actions.

For example the flag degree for a singular \(k\)-space in degree \(2m\) and sign \(\epsilon\) is
\[
 \frac{\prod_{i=0}^{k-1}(q^{m-i}-\epsilon)(q^{m-i-1}+\epsilon)}
      {\prod_{j=1}^{k}(q^j-1)} .
\]
For a single maximal family in plus type halve this number. For \(B_m,C_m\) replace the numerator by \(\prod_{i=0}^{k-1}(q^{2m-2i}-1)\). These formulas follow by choosing a flag one line at a time in the successive perpendicular quotients, then dividing by the number of flags in a fixed \(k\)-space. The verifier compares the resulting stabilizer orders to the GAP parabolic formulas.

## 3. Symplectic dimension four

For BHRD Tables 8.12–8.14 see also lines 2722–2763 and 2818–2876. In addition to §2 the symplectic-type normalizer occurs for odd prime \(q\). At \(p\equiv\pm1\bmod8\) there are two classes of order \(3840\), otherwise one of order \(1920\).

| Condition | Additional row | Classes | Order |
|---|---|---:|---:|
| \(f=1,\ p\equiv\pm1\bmod12\) | \(2.S_6\) | 2 | 1440 |
| \(f=1,\ p\equiv\pm5\bmod12,\ p\ne7\) | \(2.A_6\) | 1 | 720 |
| \(q=7\) | \(2.A_7\) | 1 | 5040 |
| \(p\ge5,\ q>7\) | \(\mathrm{SL}_2(q)\) | 1 | \(q^3-q\) |
| \(p=2,\ f>1\) odd | \(\mathrm{Sz}(q)\) | 1 | \(q^2(q^2+1)(q-1)\) |

The order-336 rank-one entry at 7 is a novelty. At \(q=3\) the dispatcher omits the paired halves and the unitary term. No extension by a graph automorphism is being counted. The fixed terms are below 20000 even if the three alternating and symmetric rows are charged simultaneously.

## 4. Symplectic dimension six and odd dimension seven

Here are all the constant rows in \(\mathrm{Sp}_6(q)\), from BHRD 8.28–8.29 and lines 2917–3023. A residue written \(\pm a\) permits either sign. In the table \(R_\ell\) denotes the set of nonzero quadratic residues modulo \(\ell\), and \(N_\ell\) the nonresidues.

| Socle | Condition | Classes | Order in the cover |
|---|---|---:|---:|
| \(A_5\) | \(f=1,\ p\equiv\pm1\bmod8\) | 2 | 240 |
| \(A_5\) | \(f=1,\ p\equiv\pm3\bmod8,\ p\equiv\pm2\bmod5\) | 1 | 120 |
| \(L_2(7)\) | \(f=1,\ p\equiv\pm1\bmod16\) | 4 | 672 |
| \(L_2(7)\) | \(f=1,\ p\equiv\pm7\bmod16,\ p\ne7\), or \(f=2,\ p\equiv\pm3\bmod8,\ p\ne3\) | 2 | 336 |
| \(L_2(13)\) | \(f=1,\ p\in R_{13}\), or \(f=2,\ p\in N_{13},\ p\ne2\) | 2 | 2184 |
| \(U_3(3)\) | \(f=1,\ p\equiv\pm1\bmod12\) | 2 | 24192 |
| \(U_3(3)\) | \(f=1,\ p\equiv\pm5\bmod12,\ p\equiv\pm2\bmod5\) | 1 | 12096 |
| \(J_2\) | \(f=1,\ p\equiv0,\pm1\bmod5\), or \(f=2,\ p\equiv\pm2\bmod5,\ p\ne2\) | 2 except 1 at \(p=5\) | 1209600 |
| \(A_7\) | \(q=9\) | 2 | 5040 |

The variable rows at lines 3024–3047 are one \(\mathrm{SL}_2(q)\) for \(p\ge7\) and one \(G_2(q)\) for \(p=2\). Lines 2878–2916 return only novelties when that option is selected. They give one order-120 row for \(f=1,\ p\equiv\pm3\bmod8,\ p\equiv\pm1\bmod5\), two order-336 rows for \(q=9\) and one order-12096 row for \(f=1,\ p\equiv19,29,31,41\bmod60\). None is added to the ordinary list.

In \(\Omega_7(q)\) use BHRD 8.39–8.40 and lines 3662–3733, 4417–4460. There are two \(G_2(q)\) classes. For prime \(q\) add two \(\mathrm{Sp}_6(2)\) classes and the monomial term. The latter is two classes of order \(2^6 7!\) at \(q\equiv\pm1\bmod8\), one of order \(2^5 7!\) otherwise. Only at 3 are there two \(S_9\) classes. Each fixed total is below \(10^7\).

## 5. The two orthogonal signs in dimension eight

For minus type, BHRD 8.52–8.53, lines 3761–3828 and 4653–4676 leave just the following rows outside §2.

* There is one quadratic orthogonal extension of order \(2|\Omega_4^-(q^2)|\).
* If \(p\ne3\) there are \(z\) classes of \(L_3(q)\) when \(q\equiv-1\bmod3\), or \(U_3(q)\) when \(q\equiv1\bmod3\). Their individual order is \(q^3(q^2-1)(q^3-\eta)\), with \(\eta=1,-1\) for linear, unitary respectively. In particular there is no missing central multiplier.

For plus type use the default branches at lines 3662–3950, 4028–4177 and 4461–4652. The following are the additional rows for \(q\ge5\).

| Family | Condition and structure | Number of classes |
|---|---|---:|
| 2 | Decomposition into eight lines, \(q=p\equiv\pm1\bmod8\) | 4 |
| 2 | Four planes or two four-spaces, either common sign | 1 per case, omitting the plus planes at 5 |
| 2 | Unordered complementary totally singular halves | 2 |
| 3 | Orthogonal extension over \(q^2\) of plus type | 2 |
| 3 | Unitary type on four extension coordinates | 2 |
| 4 | Alternating tensor \(2\otimes4\), odd \(q\) | 4 |
| 6 | Symplectic type, \(q=p\equiv\pm1\bmod8\) | 8 |
| 9 | \(2.\Omega_8^+(2)\), odd prime \(q\) | 4 |
| 9 | \(A_{10}\) with scalar kernel and \(2.A_{10}\), \(q=5\) | 4 and 8 |
| 9 | \(2.\mathrm{Sz}(8)\), \(q=5\) | 8 |
| 9 | Degree-three projective linear for \(q\equiv1\bmod3\), unitary for \(q\equiv-1\bmod3\), \(p\ne3\) | \(z^2\) |
| 9 | \({}^3D_4(p^{f/3})\) with scalars, \(3\mid f\) | \(2z^2\) |
| 9 | Spin image of type \(B_3\), including \(C_3\) at \(p=2\) | \(2z\) |
| 9 | Spin image of minus type over \(p^{f/2}\), \(2\mid f\) | \(2z\) |

The \(A_2\) order here is \(zq^3(q^2-1)(q^3-\eta)\) with the same sign convention. The last three orders are respectively \(z|{}^3D_4(p^{f/3})|,|\mathrm{Sp}_6(q)|,z|\Omega^-_8(p^{f/2})|\). The two paired-half rows and the spin \(B_3\) rows are accounted for by the three actions in [§1 and §3 of the split proof](d4plus.md).

For a direct check of the margin, the decompositions, orthogonal extensions and alternating tensors left over cost at most \(8\cdot9q^{12}+2\cdot5q^{12}+4q^{13}\). The subfields cost at most \(80q^{14}+80q^{11}\). The symplectic-type constant is at most \(8\cdot128\cdot40320\). The three fixed socles in family 9 cost at most \(4\cdot348364800+12\cdot3628800+8\cdot58240<15\cdot10^8\). The remaining variable orders together cost at most \(8q^8+32q^{10}+16q^{14}\), using \(|{}^3D_4(u)|<2u^{28}\) and \(|\Omega^-_8(u)|<2u^{28}\). Thus
\[
 B_* =96q^{14}+4q^{13}+82q^{12}+80q^{11}+32q^{10}+8q^8+16\cdot10^8
\]
suffices. Here each alternating tensor stabilizer has order \((q^3-q)|\mathrm{Sp}_4(q)|<q^{13}\) by the actual constructor. The monomial rows, when present, are included among the eight decompositions. To compare with the general bound \(B\) in [the split proof](d4plus.md), subtract and collect terms to obtain
\[
 B-B_* =16q^{14}(q-1)+124q^{13}+1118q^{12}
       +16q^{10}(3q-2)+8q^8(26q-1)+211\cdot10^{10}-16\cdot10^8>0 .
\]
At \(q=5\) the order sum \(B_*\) is \(616661718750\). With the same three subspace events the direct failure bound is \(2196684283916723/3941802978515625< 14/25\). The [source check](verify_bhrd_atlas.py) verifies the comparison and both endpoint fractions.

## 6. What the source calculation proves

The reader translates the control flow of the pinned symplectic and orthogonal dispatch to constructor labels. It retains the conditions, loops, constituents, conjugator lists, class multiplicities and stored order assignments. For the five families above it compares the resulting multisets, including parameters and covering orders, with a separate inventory in `expected`. In particular `SemilinearMatrixGroups.gi`, lines 555 and 909, supply both the cubic symplectic and negative orthogonal extension formulas. Matrix generation is unnecessary. Constructor orders, standard order formulas and the classification are external mathematical inputs.

For the low-dimensional guards the common modulus is \(3120=\operatorname{lcm}(16,12,5,13,60)\). Test \(2,3,5,7,11,13\) separately and use a prime at least 17 in each of the 768 reduced residue classes. Beyond \(f=2\) the non-subfield tests use parity, divisibility by three, and the residue of \(q\) modulo three, apart from small-field cutoffs checked individually. Thus \(3\le f\le8\) represents a full cycle. In family 5 the loop has one iteration for each prime divisor of \(f\), with only \(b=2\) distinguished. The odd iterations have the same formula with independent parameter \(u\). The inequalities in the proof sum them for arbitrary \(f\). Runs with several distinct prime divisors test the loop separately. Polynomial inequalities for unbounded \(q\) are justified in the proofs, independently of these evaluations.

In the other dimensions up to twelve used by [the intermediate estimates](rank_bounds.md) the input is a uniform class bound and a short list of fixed point ratio exceptions. No individual BHRD class total is needed there. The verifier also checks the package test counts through degree twelve and tests the uniform allowances on further fields. In particular [the package erratum](https://gap-packages.github.io/ClassicalMaximals/doc/chapA_mj.html) to BHRD Proposition 4.9.37 and Table 8.81 matters for exact lists. In \(\mathrm{Sp}_{12}(p^3)\) with \(p\ne2\) and \(p\equiv\pm2,\pm3\bmod7\), for the indicated \(L_2(13)\) row, \(q\equiv\pm1\bmod28\) gives six classes of order 4368, otherwise three of order 2184. The tests use \(q=27,125\) respectively. The cross-characteristic allowance in [the class count](class_count.md) includes both possibilities.

