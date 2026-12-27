# Final referee report on Kourovka Notebook 21.25

**Verdict — VERIFIED_AFTER_FIXES.** I find no outstanding gap in the amended classification-based, computer-assisted proof. The two erroneous numerical assertions in the incoming Round 2 text required correction. The three residual source questions identified in Round 3 are resolved below. This verdict concerns the [merged proof](patched/solution.md) and the exact files in the [delivery manifest](MANIFEST.json).

The theorem asserts existence for every pair of prime divisors of the order of a finite simple group, allowing equal primes. The proof uses CFSG and published structure, representation and maximal subgroup theorems. I have audited the use of these inputs in the disputed steps and checked the finite certificates. The Lean files prove auxiliary theorems. The universal statement in the external Formal Conjectures repository remains unproved in Lean.

## 1. Provenance and merge

The 64-file Round 2 tree agreed with the submitted SHA-256 manifest of Round 3. I applied the eight changed files and checked the exact unified diff and the corrected manifest before further editing. The original witness files and character degree data are byte-identical to the incoming files. The final tree adds two Lean sources, two independent Python checks, a [class inventory](patched/classical_rows.md), the [new verifier](patched/verify_bhrd_atlas.py) and both complete source distributions. The Round 3 independent check uses a local data path and the name `independent3.py` to preserve the earlier checker.

The [textual diff from Round 2](round4.diff) excludes the two new binary archives. The [delivery check](verify_delivery.py) verifies the incoming manifests, surviving repairs, data, internal references, final hashes, exit codes and exact axiom records. [Delivery output](delivery_checks.txt) records its result. All 21 Markdown chapters are reachable from the main file. No replay in `patched/` needs either earlier audit directory or a network connection.

| Corrected issue | Disposition in the final proof |
|---|---|
| Symplectic degree six | The cubic extension has order \(3q^3(q^6-1)\), which is \(121059792\) at 7. The invalid individual estimate was replaced by a joint bound \(<13q^9\). The [proof](patched/low_rank.md), [shifted polynomial check](patched/low_rank.py) and [Lean calculation](patched/Audit3.lean) agree. |
| \(G_2(5)\) | The maximum of the stated upper bounds is \(82611/1937500\) at 7. All three primes are checked in [the numerical log](logs/g2_check.txt). |
| Suzuki and small Ree subfields | [The arithmetic test](patched/audit.py) checks the actual inequalities and the equality at Suzuki parameter 8 over 2. |
| Twisted \(D_4\) torus | [Section 3](patched/triality.md) identifies the cyclic subgroup with a rational torus by conjugating an order-prime subgroup, using the root test and connected centralizer, then comparing orders. |
| Subfield descent | [The class count](patched/class_count.md) descends the normalizer projectively by its intertwiner lines. The smaller similarity group has order at most \(4u^D<q^D/8\) in the range used. |
| Trace convention and rank one | [The supplementary argument](patched/other_classical.md) specifies the trace in characteristic two. [RankOne.lean](patched/RankOne.lean) proves the totient cutoff and the conditional nonsplit criterion. |

## 2. Source identity

The [upstream comparison](upstream.py) was run against the official distributions. The [record](upstream.txt) includes the URLs, digests, path counts and differences.

* [ClassicalMaximals v1.4](https://github.com/gap-packages/ClassicalMaximals/tree/v1.4) agrees byte for byte on all 135 files with the supplied directory. All 128 common files match the [release tarball](https://github.com/gap-packages/ClassicalMaximals/releases/download/v1.4/ClassicalMaximals-1.4.tar.gz). The other seven paths in the supplied tree are repository metadata. The packed tree has content digest `60d5c2d91a32e99ba2da398f288b1b97cf107f57f1cde6d3ce5989244b20f5a1`, formed by hashing the sorted concatenation of each UTF-8 relative path, a zero byte and the raw SHA-256 file digest. The ZIP byte hash is separately recorded in the manifest.
* The supplied [CTblLib 1.3.11 archive](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz) agrees byte for byte with the maintainer's distribution. Its SHA-256 is `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`.

The [run on the supplied files](src_test.txt) and the [isolated run on the bundled archives](logs/sources.txt) produced the same output. Both readers reject an unreviewed source digest. The sources authenticate entries used by the proof. They do not supply an independent proof of the underlying classifications.

## 3. Classical maximal subgroups

The [package manual, §3.1](https://gap-packages.github.io/ClassicalMaximals/doc/chap3_mj.html) specifies quasisimple matrix groups, one representative per conjugacy class, stored orders and completeness through dimension 12. The program reads the GAP dispatch, including conditions, early returns, list operations, conjugating elements and size assignments. It uses descriptors in place of constructing matrices. A second inventory computes the predicted rows with signs, parameters, covering orders and multiplicities. Flags give independent parabolic indices. Exact equality of multisets is required before charging orders to the bounds. The [appendix](patched/classical_rows.md) gives the corresponding GAP locations and the reduction of the field predicates.

| Matrix group | Parameter choices | Ordinary row occurrences | Excluded family 9 novelty occurrences |
|---|---:|---:|---:|
| \(\mathrm{Sp}_4\) | 6,211 | 55,102 | 1 |
| \(\mathrm{Sp}_6\) | 6,212 | 78,358 | 387 |
| \(\Omega_7\) | 6,199 | 80,209 | 0 |
| \(\Omega_8^+\) | 6,212 | 252,936 | 0 |
| \(\Omega_8^-\) | 6,212 | 83,800 | 0 |
| **Total** | **31,046** | **550,405** | **388** |

These totals count occurrences across the test parameters. In particular 388 counts repeated instances of a few exceptional predicates. Small characteristic and equality cases are tested separately. The remaining prime predicates reduce to the 768 units modulo 3120. After the two exceptional exponents a full period of six suffices for the non-subfield tests, with small cutoffs separated. The subfield loop is handled for an arbitrary prime divisor of the extension degree, with a separate quadratic case. The manuscript proves the growth bounds for arbitrary fields. A finite range of evaluations alone would not imply them.

The center lies in every maximal of the perfect matrix group. Passage to the simple quotient preserves the indices and class multiplicities. Both orders in a reciprocal index must be taken in the same cover. The relevant odd Sylows lift uniquely through the central 2-kernel. In minus type the standard form is the one fixed by GAP's `Omega`, as required by [the warning in §3.2-7](https://gap-packages.github.io/ClassicalMaximals/doc/chap3_mj.html). The audit preserves distinct ordinary classes fused by outer automorphisms. It compares the separate family 9 novelty branches and uses the ordinary dispatch for the geometric families. A nonmaximal intersection with the simple group contributes no new maximal class.

I found one particularly relevant published correction. The [package erratum to BHRD Proposition 4.9.37 and Table 8.81](https://gap-packages.github.io/ClassicalMaximals/doc/chapA_mj.html) changes the \(L_2(13)\) row for \(\mathrm{Sp}_{12}(p^3)\) under the stated congruences. The code finds six classes of order 4368 at 27 and three of order 2184 at 125. The proof in this range uses uniform bounds, which cover both cases. No endpoint needs enlarging. The checker also reproduces all 156 applicable GAP test counts for 14 symplectic and orthogonal families through degree 12 and checks 852 additional models against the class and fixed point ratio allowances. These latter tests supplement the uniform proof. No exact high-dimensional row count is inferred from a sample.

## 4. Geometric conventions and the two triality arguments

I checked the printed [Kleidman–Liebeck excerpt, pp. 3–5](https://assets.cambridge.org/97805213/59498/excerpt/9780521359498_excerpt.pdf#page=3). Table 1.2.A and the definition following it give the intersection convention for the eight geometric families. Conditions (a)–(c) for \(\mathcal S\) give the simple socle, absolute irreducibility of its lifted representation and the subfield exclusion. Theorem 1.2.1 applies with the acting group \(G_0\) itself. The qualification in case (iii) concerns extensions outside \(\overline\Gamma\). Nothing in this argument treats a semidirect product by triality as a natural projective semilinear group.

The counts in [Guralnick–Kantor–Saxl, Lemma 2.1](https://pages.uoregon.edu/kantor/PAPERS/GKS.pdf#page=5) are for projective similarities. The [class-count proof](patched/class_count.md) splits by at most the similarity index, excludes field and triality fusion and bounds family 5 directly. It needs no subsequent logarithmic estimate in part (e). Paired totally singular summands, unitary extension structures and quadratic refinements in a symplectic space are in families 2, 3 and 8. An ordinary rational tensor decomposition in family 7 is distinct from a Frobenius orbit of tensor factors. The [tensor chapter](patched/tensor.md) fixes the coefficient twist at the wrap by \(F_p^e(g)=\delta^{-1}(g)\). It uses [Steinberg, §§2–3](https://doi.org/10.4153/CJM-1960-054-6) for ordinary automorphisms, [Lübeck, Theorems 2.1–2.3](https://www.math.rwth-aachen.de/~Frank.Luebeck/preprints/smdegdefchar_v2.pdf) for highest weights, tensor products and restriction, and [Geck–Malle, Examples 1.2.19 and 1.4.21](https://arxiv.org/pdf/1608.01156) for the exceptional isogenies.

For [split \(D_4\)](patched/d4plus.md), the pinned three-cycle \(\gamma\) commutes with split Frobenius and induces an automorphism of the simple quotient. The kernels of the three degree-eight representations can be permuted. Applying \(\gamma^i\) to a pair preserves its product distribution. A union bound over the three actions needs no mutual independence. The two spin cocharacter lines of paired halves cycle to the vector line, which fixes a rational six-space. The two half-spin restrictions to \(D_3\) have four-dimensional natural and dual summands interchanged inside the stabilizer. Thus the \(z=(2,q-1)\) line classes and the \(2z\) irreducible spin images are accounted for, in agreement with the package. The checker enumerates all 24 roots and the three eight-weight orbits.

For [\({}^3D_4\)](patched/triality.md), \(\gamma F_q\) is instead the defining endomorphism. The graph action has no nontrivial fixed central point, and the lattice index four is invertible at odd primes. The Weyl coset calculation is used only in this twisted problem.

An independent order sum from the actual split rows gives \(B_*(5)=616661718750\). Coefficient summation proves \(B_*\le B\) for every \(q\ge5\). With the common subspace estimate the direct bound is \(2196684283916723/3941802978515625<14/25\) at 5. The following [original endpoint tests](logs/low_rank.txt) therefore remain valid.

| Family | First \(q\) | Certified failure bound | Comparison |
|---|---:|---:|---:|
| Symplectic 4 | 17 | \(68877227/96884360\) | \(<3/4\) |
| Symplectic 6 and odd orthogonal 7 | 7 | \(1651732666643/2366860111371\) | \(<7/10\) |
| Split orthogonal 8 | 5 | \(3381803234986973/3941802978515625\) | \(<9/10\) |
| Minus orthogonal 8 | 5 | \(2899082870914303/3941802978515625\) | \(<4/5\) |

The lower fields contribute 325 directly replayed pairs in 21 models, already included in the grid.

## 5. Tits group and exceptional checks

The [Tits proof](patched/ree4.md) now uses the simple table `2F4(2)'` of order 17,971,200. It has no dependency on printed ATLAS p. 74. The reader resolves `Maxes` in `data/attr_maxes.json`, the ordinary table records and the `ConstructPermuted` aliases. The eight orders in table order are

\[
11232,\ 11232,\ 10240,\ 7800,\ 6144,\ 1440,\ 1440,\ 1200 .
\]

All eight subgroup fusions have the required domain length, preserve the identity and satisfy class centralizer divisibility. The two pairs with repeated orders have distinct stored fusion maps. Counting the listed classes separately is essential. The ambient index-two extension has a separate table. The local Sylow normalizer ratios follow from the flag, torus and normal Sylow arguments in §2 of the chapter. The source verifier compares them to the executable list and evaluates the diagonal bounds exactly.

| Prime | Sylow order | Normalizer ratio | Diagonal sum |
|---:|---:|---:|---:|
| 3 | 27 | 8 | \(1/800\) |
| 5 | 25 | 48 | \(35/4992\) |
| 13 | 13 | 6 | \(33/6400\) |

The ambient groups \(G_2(q)\) are exceptional. [The revised chapter](patched/G2.md) therefore uses [Cooperstein, Theorems 2.3–2.4](https://doi.org/10.1016/0021-8693%2881%2990241-6) and [Kleidman, Theorem A](https://doi.org/10.1016/0021-8693%2888%2990239-6) for the general fields. The CTblLib order multisets agree exactly at 3 and 4, including one \(J_2\) at 4. At 5 the numerical estimate also charges 1092 and 504. Those two orders do not occur in the simple maximal list. They only increase the upper bound. No needed class was missing.

## 6. Replay and formal scope

Both stages exited 0. There are 23 core Python jobs, one source job, eight Lean compilations and one Lean version probe. The driver and five imported Python libraries account for the other six Python files. The replays used a two-processor affinity limit, at most two workers and `lake env lean -j2`. All numerical library thread limits were set to one. See the [commands and hashes for the core](logs/core_runs.json), [source job](logs/sources_runs.json), [core inputs](logs/core_inputs.json), [full source-stage input manifest](logs/sources_inputs.json) and [reproduction guide](patched/verification.md).

| Disjoint witness data | Cases |
|---|---:|
| [Permutation grid](logs/grid.txt) | 3,014 |
| [Binary large ranks](logs/large.txt) | 40,411 |
| [Binary orthogonal](logs/orthogonal.txt) | 33,036 |
| [Binary orthogonal dimension 14](logs/rank7.txt) | 72 |
| [Other matrix witnesses](logs/matrix.txt) | 436 |
| **Total** | **76,969** |

The independent checks recover 322 named models and 4,158 repeated-prime cases. The [second binary reconstruction](logs/binary_full.txt) verifies all 73,447 binary word certificates. The [first independent audit](logs/independent_audit.txt) and [Round 3 computation](logs/independent3.txt) agree on the data and arithmetic. For the 9,958 smaller nonbinary cases, 9,474 pass inequalities, 48 have grid witnesses and 436 have separate matrix witnesses. The [partition](logs/coverage.txt) matches exactly. These counts overlap the witness inventory. The [exhaustive replay](logs/enumerate_small.txt) regenerated the supplied counts, and the [independent alternating model](logs/small_counts.txt) confirmed both extremal small examples.

The toolchain reported [Lean 4.36.0](logs/lean_version.txt). All eight files compiled, including [Audit3](logs/lean_Audit3.txt) and [RankOne](logs/lean_RankOne.txt). The regenerated combined file matched the submission. All 49 printed axiom lines equal the required list `[propext, Classical.choice, Quot.sound]`. The [declaration record](logs/axioms.json) contains 32 distinct names after counting the combined file and two repeated lemmas only once. No declaration under test imports the conjecture as an assumption. The Lean flag is specific to this collection of auxiliary results.

## 7. Recommendation

I recommend the corrected version as a handwritten proof with computer-checked finite cases and explicitly stated classification dependencies. The new checks resolve the three source objections by using the versioned GAP sources, the printed natural-group theorem and the separate split and twisted arguments. I found no understated maximal-class charge in the corrected bounds. The machine checks establish the reported finite and formal results within their stated scope. The conclusion for all finite simple groups also uses the mathematical deductions in the linked chapters.
