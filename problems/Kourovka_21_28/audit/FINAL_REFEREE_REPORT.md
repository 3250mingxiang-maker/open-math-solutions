# Kourovka 21.28 · Round 3 independent referee report

**Recommendation — VERIFIED_AFTER_FIXES.** I recommend acceptance of the [revised manuscript](patched/solution.md) as a computer-assisted proof conditional only on the stated external mathematical results and the identified character-table data. I found two places where the citation as used was too broad. Both have been repaired in the text. I also strengthened checks that could previously accept omissions or a wrong assignment. I find no outstanding mathematical gap in this version.

This judgment concerns the universal inequality and the indicated example of equality. It makes no assertion about uniqueness of equality, priority or journal acceptance. The Lean supplement verifies a reduction and supporting lemmas. The classification and the resulting estimates remain part of the written and computational proof.

## 1. Scope and method

I copied the Round 2 tree into this directory and replayed it before changing its sources. I reviewed the manuscript, all three appendices, both Lean files, the inventory programs, the two fusion readers and the underlying computations. I formed the principal mathematical checks before comparing with the previous report. The [new calculation](sanity.py) imports no submission code and reads no generated ledger. I repeated the suite in fresh processes with prior generated outputs set aside and the bundled subgroup sources as the default. I left the earlier submission and the Formal Conjectures repository unchanged.

I distinguished three questions throughout. Does the classification supply an exhaustive set of possible stabilizers? Does each test exclude the **whole** such stabilizer? Does the implementation give a sufficient lower bound with the required field restrictions? A replay can establish the last point only after the first two have been resolved mathematically.

## 2. Repairs made in this round

### Odd characteristic in §22.2

[Burness–Korhonen, proof of Proposition 5.4, p. 29](https://arxiv.org/pdf/2503.03423#page=29) specializes to even \(q\) before giving the \(A_1^4\) embedding. I retained that argument in even characteristic. For odd \(q\), [BHR, Table 8.51, row 4](https://www.cambridge.org/core/books/abs/maximal-subgroups-of-the-lowdimensional-finite-classical-groups/tables/E93516E412E7226B7535F385BED059C1) gives a normal index-two central product of \(\mathrm{SL}_2(q^3)\) and \(\mathrm{SL}_2(q)\). Its center has order two because the quotient by the common involution is centerless, including at \(q=3\). Every element of the full extension therefore centralizes this involution. A selected regular semisimple element centralizes only its torus, of odd order \(\Phi_{12},\Phi_3^2\) or \(\Phi_6^2\). This excludes both cosets. The argument now appears in §22.2 and [Appendix B2](patched/Exceptional.md).

### Scope of the classification for \(E_8\)

[Burness–Thomas, Theorem 5.1](https://arxiv.org/pdf/2005.11553) assumes that the finite stabilizer contains no maximal torus of the simple group. At small fields containment of the finite points does not identify a maximal-rank algebraic normalizer. I anchored B4 in the unconditional division in [Craven, §2, pp. 7–8](https://arxiv.org/pdf/2103.04869#page=7), [Craven, Theorem 3.1](https://arxiv.org/pdf/2102.11096) and [Burness–Korhonen, §2 before Remark 2.16](https://arxiv.org/pdf/2503.03423#page=15). Craven's discussion on pp. 2 and 17 also gives the rank-one bound used in §23.3. This avoids relying on that extra torus hypothesis or an unpublished elimination, including over the binary field.

### Verification and exposition

* The old checks of extracted columns and row numbers could accept a change from triality to \(A_1\) in C7/7 with the row count unchanged. I demonstrated this at the assignment stage with the downstream calculations disabled. The submitted row itself was correct. The [revised verifier](patched/verify_exceptional_inventory.py) also pins the reviewed tuples of row key, cells, ambient type and test. A digest detects later changes. The interpretation of the printed formula remains a mathematical check.
* The order list and the comparison for \(\mathrm{PSL}_2(s)\) both used the same generator. An independent trial-division calculation now checks every parameter and every field factor in \(fs(s-1)(s+1)\). Each bound now has a field range, to be intersected with the source conditions. Small fields have their own fusion entries.
* Six zero placeholders disabled distinct-label counts in the [independent fusion reader](patched/independent_audit.py). It now enforces those counts, the full repeated-label multisets and the 232-map total. In §13 I identified both repeated \(A_7\) labels using the [CTblLib list for \(U_4(3)\)](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/U4%283%29.html). The existing order exclusions apply to all four copies.
* The classical replay now defaults to the bundled snapshot. An explicit path still permits an external source comparison. I corrected a stale reference to a missing file in the Weyl program and documented the smaller axiom list of one lemma. The [delivery checker](check_delivery.py) now checks both sections of the Lean log, bound ranges and five deliberate corruptions.

## 3. Mathematical assessment

### Reduction, alternating groups and small tables

Every proper subgroup of a simple group is core-free. Passing to a maximal overgroup only decreases the set of missed classes. The abelian action is regular. For alternating groups I checked the action on the natural letters, including the equal halves, the block-system estimates, the parity term for isolated cycles, the Bonferroni correction at residual sizes 0 and 1, and the separate primitive cases of degrees 5–7. For degree 12 the prime-only bound \(12029/42525\) already suffices for the target. [Jones, Theorem 1.2](https://arxiv.org/pdf/1209.5169) also permits the indicated 9-cycle for the stronger estimate. The sporadic minimum \(2197/7425\), the soluble-stabilizer result and the alternating subset estimate are the uses of [Burness–Fusari, Theorems A(ii), B and §2](https://arxiv.org/pdf/2409.01043).

I checked the small-field handoffs in §§2, 7–9, 13 and 16 against the explicit lists and exceptional isomorphisms. In dimension three the possible failures have the four table checks at \(L_3(2), L_3(4), U_3(3), U_3(5)\). In rank two the identities \(S_4(2)'=A_6\), \(S_4(3)=U_4(2)\) precede the separate \(q=4,5\) tables. The groups \(G_2(3),G_2(4),G_2(5),{}^3D_4(2)\) and \(F_4(2)\) have 10, 8, 7, 9 and 14 distinct maximal labels. The four selected \({}^2E_6(2)\) fusions serve only the \(O_{10}^-(2)\) and \(\mathrm{Fi}_{22}\) cases. The other families use the general argument.

The [ordinary-table scan](patched/atlas_scan.py) checks a pinned archive, class sums, unique literal triples and the available source centralizers. Its 1,262 maps into 108 simple targets include 778 maximal-list matches and 896 maps with both centralizer vectors. I used [the library's Maxes convention](https://www.math.rwth-aachen.de/homes/sam/ctbllib/doc/chap3_mj.html) only where stated. Different embeddings sharing a label need separate justification. Besides §13, the repetitions at \(L_3(2),L_3(4)\) miss order 7, and both \(L_2(13)\) embeddings at \(S_6(3)\) satisfy the lifted exponent test. I checked the [second \(S_9\) label in \(O_7(3)\)](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/O7%283%29.html) directly. Its 30 entries hit 28 distinct target classes.

### Classical families and the whole stabilizer

For [Appendix A](patched/Classical.md) I compared the containing structures with the two Holt–Roney-Dougal accounts of the KL lists for [linear, unitary and symplectic](patched/research/HR05.pdf) and [orthogonal](patched/research/HR.pdf) groups, the relevant [BHR tables](https://www.cambridge.org/core/books/abs/maximal-subgroups-of-the-lowdimensional-finite-classical-groups/tables/E93516E412E7226B7535F385BED059C1) and the bundled GAP sources. The 59 clauses include two linear intersections already reducible. The projection gives 34 geometric functions, 48 constructors and 89 call sites. The 171,392 observed copies illustrate finite coverage. Exhaustion in arbitrary dimension uses the subgroup theorems, the containing structures and the large-rank arguments.

* For a tensor or block stabilizer, a prime part above the permutation degree fixes the factors. Pure-tensor proportionality forces the individual similitudes. The GAP prime-power filter alone would miss \(36=6^2\), the only mixed-prime base in the stated range. In ambient plus type, both \(O_6^\pm\) choices in odd characteristic and the symplectic factors have dimension 6. The bound uses the same retained long cycles for all three choices. An even base with at least two distinct primes and an odd tensor exponent at least three gives dimension at least 216.
* In A3 the displayed unipotent matrices preserve \(xy+cz^2\) by substitution. A mixed invariant pairing would be invertible by absolute irreducibility. The polynomial identity has degree at most \(2+2q<q^2\), even \(8<9\) at \(q=3\). Its linear coefficient forces \(N^{\mathsf t}B=0\) with \(N\ne0\). Consequently the two conjugate summands are orthogonal with nondegenerate restrictions. Extension-linear squares have reciprocal spectra. The square-subfield argument independently uses the impossibility of a commuting square root of a single even cycle.
* For split \(D_4\) I matched the paired BHR 8.50 entries, their multiplicities and the outer-only N1–N6 restrictions. Away from small fields, residues of units modulo 24 have exponent two. Powers of 2 alternate from exponent 3 and powers of 3 alternate from exponent 1. Together with the small-field distinction, primality of the field parameter, parity of the exponent and divisibility by 3, this gives 38 states. The square branch is separate. The final loop appends one same-type subgroup for **each distinct odd prime** dividing the exponent. The cubic triality row is additional. All 108 multiset comparisons passed, with 17, 27, 23 and 55 classes at \(q=2,3,4,5\).
* I checked the primitive-divisor exceptions and the product alternative against [Guralnick–Malle, Lemma 2.1, Theorem 2.2 and Table 1](patched/research/gm.pdf). I checked the exceptional large subgroups against [Burness–Wang, Theorem 1 and Tables 1–2](patched/research/bw.pdf), including \(PSp_4(7)<L_{24}(2)\), the two \(U_{16}(2)\) rows, the dimension-11 correction and index 10 for unitary factors. In §17, odd primitive parts are independent of the spinor sign. At \((q,d)=(2,6)\) order 9 works only with the stated restrictions. In §19.2 a partially present primitive power counts as missing, which is necessary for exhaustion of the binary order tree.

### Exceptional lists, tori and normalizers

I matched the physical rows of [Craven on \(F_4,E_6,{}^2E_6\)](patched/research/cr.pdf) and [Craven on \(E_7\)](patched/research/e7.pdf) against [Appendix B](patched/Exceptional.md). Tables C1, C2, C3, C7, C8, C9 and C10 give \(14+12+8+15+19+24+23\) rows. E1.1, E1.2 and E4.1 give \(29+2+36\). That totals 182. For E1.2 the subgroup is in the last column. I checked the novelty designations, including those indicated by a caption, the \(A_2\) normalizers where the precise intersection in \(E_7\) is unsettled, and the odd-power condition on the Ree inclusion. The 1,026 [ledger records](patched/exceptional_inventory.json) include deliberate extra tests. There are 1,000 bounds and 26 outer-only entries, five of them from BHR 8.42.

* The subfield factor and covering center must **divide** the numerical multiplier. In \(E_6^\pm\) they divide \(3\cdot3\), in \(E_7\) they divide \(2\cdot2\). The twisted square-root inclusion in split \(E_6\) is checked separately. Twisted \(E_6\) as parent takes odd extension degree. For \(q<64\), the possible prime degrees are among \(2,3,5\) with \(r\le7\). The tail uses \((r+1)/(q-1)\le1/7\) for \(q=r^b\ge64\).
* In rank two and triality I checked BHR 8.30, 8.41, 8.42 and 8.51. For the large Ree groups I used [Wilson, Theorem 20](https://citeseerx.ist.psu.edu/document?doi=f88aafc7460262afb4a428567092e1344a8288b0&repid=rep1&type=pdf#page=29) with Craven's Remark 4.11. All three \(\mathrm{PGL}_2(13)\) classes at 8 are included. The same order calculation suffices for each.
* In \(E_8\) the eight Levi diagrams, nineteen signed subsystem alternatives and ten torus entries agree with [LSS Tables 5.1–5.2](patched/research/LSS.pdf). The checks retain both square-field unitary rows. A rational cycle of \(j\) components uses the composite twist over \(q^j\). Taking the **union** of their primitive supports permits index 24, for example for \({}^3D_4(q^2)\). For triality, cancellation of \(q^{4j}-1\) before combining supports matters at \(j=1\) in \(F_4\). I retained the characteristic-three \(F_4\) of [BK, Lemma 9.4](patched/research/inv.pdf), the odd-index alternatives, the local and Borovik groups and the subfield case.
* For Type V I checked [BT, Theorems 7.2–7.3](patched/research/BT.pdf), [Craven, Theorems 1.1 and 3.1](patched/research/Craven-medium.pdf) and [Litterick, Theorem 0 and Table 1.0](patched/research/lit.pdf). The defining-characteristic statement about the rational normalizer after Theorem 1.1 matters here. The upper list includes the small isomorphisms, \(L_2(37)\), the enlarged alternating range and all 414 prime powers \(4\le s\le2624\). There are 443 order multiples in total. Existence or uniqueness of embeddings is unnecessary once an order multiple covers every possible extension.

For [Appendix C](patched/Certificates.md) I checked the normalizer argument inside the algebraic group. The \(D_8\) diagram interchange swaps the two spinor cosets and cannot preserve the chosen even overlattice. The \(E_7A_1\) factors cannot be exchanged. In \(E_6\) the class of \(\omega_1\) has order three, excluding its negation by the Weyl group. Opposition gives the specified twisted \(D_5\) and central line. The preimage contains the full central kernel inside the lifted torus, so the simultaneous tests use connected rational subgroups without requiring surjectivity on rational points of a central isogeny.

In the averaging argument the objects counted are stable **algebraic** tori. Lang's theorem gives the rational normalizer quotient, and the maximal-torus and unipotent counts in the connected centralizer give the same weight for each semisimple part. For the projection test, changing tori through the powered element changes the Weyl representative by reflections killed by the projection, up to conjugacy. In the small field \(q=3\) the three regular proportions for triality give \(179280/604513\). For \(F_4(3)\) the independent point count gives \(179334/604513\).

The [Weyl check](patched/logs/weyl_classes.txt) uses root-set orbits for 30 small \(E_7\) and 12 small \(E_8\) classes. For the other 30 and 100 it counts commuting isometries of a simple basis. Trivial diagram symmetry identifies the isometry group with the Weyl group. Pairwise distinction and size sums give 60 and 112 classes of total sizes 2,903,040 and 696,729,600. I also checked the lattice argument on the fundamental weights and the unimodular diagonalization used in the [independent exceptional arithmetic](patched/logs/exceptional_audit.txt).

## 4. Independent numerical checks

The [standalone script](sanity.py) uses only Python's standard library. It reads four named files in the original CTblLib archive by splitting literal record markers. It constructs \(W(F_4)\) from four Euclidean reflections and counts singularities of \(A^2+I\) and \(A^4+I\). For the two geometric rows it sums disjoint long-cycle weights. For \(B_4(3)\) it enumerates all 384 signed permutations and the coordinates of even total parity. For the binary rank-12 test it sums directly over two partitions. All comparisons use integers or rational numbers.

| Check | Exact result | Independent evidence |
|---|---:|---|
| Tits, subgroup of order 6,144 | \(89/325\) | Classes 8, 14, 17, 18, of mass \(1/50+1/10+2/13\). Exactly 4,921,344 of 17,971,200 elements |
| Second \(S_9\) in \(O_7(3)\) | \(15141031/32752512\) | Exact fusion vector and image complement, index 12,636 |
| \(F_4\) triality | \(563/2040\) | 228 elements with \(\Phi_4\), 144 with \(\Phi_8\), 780 with neither, none with both |
| \(36=6^2\), plus type | \(14434739893361/32770198583503\) | Rank 18 long cycles below length 18 |
| Small-rank geometric minimum | \(38890164/140590927\) | \(B_{16}\), cubic restriction. Degrees \(11,13,20,22,26,28,32\) |
| Bounded-exponent minimum | \(147/533\) | Dimension 9 over 3 with multiple \(2\operatorname{lcm}(1,\ldots,11)=55440\) |
| Additional binary branch in §19.2 | \(52794/192763\) | Plus rank 12, missing \(7,8,11\). Margin \(2143/62647975\) |

The [full independent audit](patched/logs/independent_audit.txt) compares the 209 geometric tests, including 21 full partition sums, and the 85 cutoff tests with 132 individual fields. It also explores 96,027 maximal feasible sets in the binary calculation. The short script checks the specified extremal values. Identification as minima over the respective finite lists uses the full runs. No rounding determines acceptance.

## 5. Replay evidence and formal scope

| Test | Outcome |
|---|---|
| [Base stages](patched/logs/base.json) and [inventory stages](patched/logs/inventory.json) | Seven plus two, all exit 0. The [CHEVIE comparison](patched/logs/check_chevie.txt) matched 246 records from seven files |
| [First numerical suite](patched/verification.txt) and [second numerical suite](patched/round2-verification.txt) | Eleven plus two programs, all exit 0 |
| [Guards](patched/logs/guards.json) and [delivery tests](patched/logs/integrity.json) | All 31 Python modules reject optimized execution. Five negative tests rejected |
| [Before and after](evidence/comparisons.txt) | The numerical logs, fusion outputs, classical ledger and Lean log agree byte for byte. All 1,026 exceptional records agree on every prior field. The 1,000 bounds now specify their domains |
| [Standalone checks](evidence/sanity.txt) | All seven exact results reproduced |

Four tests deleted one item at a time. These were a triality class over 8, the twisted square-subfield row, the nonisometric orthogonal constructor and the field factor 11 of \(\operatorname{Aut}(L_2(2048))\). The fifth substituted \(A_1\) for the triality test while keeping the same keys.

I used Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, inside the specified Formal Conjectures checkout. [Reduction.lean](patched/Reduction.lean) and [TorusBridge.lean](patched/TorusBridge.lean) both exited 0 with `lake env lean -j2`. I found no proof holes, added axioms or admissions in either. The [13 submitted reports](patched/lean.log) contain the exact list `[propext, Classical.choice, Quot.sound]` twelve times. The sole exception, `avoid_of_power`, uses only `[propext, Quot.sound]`. The union is exactly the three requested axioms. I also [checked all four remaining helpers](evidence/helper-axioms.txt) by adding only print commands to a separate copy. Three use the full list and `misses_iff` uses only `propext`.

The left side of the reduction matches the [original proposition](patched/research/problem.lean.txt) literally. Its right side still requires the maximal-subgroup inequality for all nonabelian finite simple groups. The four-class lemma assumes the representatives and their class properties. The torus lemma assumes its averaging identity and the exclusion implication. The repository's original open theorem still contains its placeholder. The Lean audit flag refers to the two submitted files alone.

### Reproduction

Run from this audit directory in PowerShell with Python 3.12.10, SymPy 1.14.0, PyMuPDF 2.1 and the specified Lean checkout. The audit used a two-processor affinity mask, Lean `-j2` and serial numerical stages with library thread limits of one or two.

```powershell
$env:OMP_NUM_THREADS = $env:MKL_NUM_THREADS = $env:OPENBLAS_NUM_THREADS = $env:NUMEXPR_NUM_THREADS = '2'
$env:LEAN_NUM_THREADS = '2'
.\patched\verify_lean.ps1
python -B patched\verify_all.py
python -B check_delivery.py
python -B sanity.py
.\check_helpers.ps1
```

The external dependencies are substantive. I used the published classifications and stated preprints, including the November 2026 Burness–Wang preprint, and accepted the identified CTblLib groups and fusions as data. Where a later source reproduces a classification I checked the relevant formulation, including BHR for the low-rank lists, Holt–Roney-Dougal for the KL structures and Wilson with Craven's correction for Malle. I did not reconstruct the classification of finite simple groups, reprove those subgroup theorems or reconstruct every library embedding. The source-to-test assignment is subject to ordinary mathematical review. Within that scope I recommend sign-off on the revised tree.

[Machine-readable decision](AUDIT_RESULT.json) · [Manuscript](patched/solution.md) · [File hashes](SHA256SUMS.txt)
