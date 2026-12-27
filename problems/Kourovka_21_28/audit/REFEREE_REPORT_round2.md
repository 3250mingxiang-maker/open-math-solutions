# Kourovka 21.28 · Final referee report

**Verdict — VERIFIED_AFTER_FIXES.** I recommend acceptance of the [amended computer-assisted proof](patched/solution.md) on the usual basis that the cited classification results and the identified character-table fusions are valid. I found no counterexample, no fatal flaw and no remaining unassigned maximal-subgroup family. The Tits action realizes \(89/325\). The Lean result is narrower than the paper theorem.

The recommendation applies to the merged version in this directory. The initial submission omitted groups, misstated a cyclotomic restriction and used an incomplete parser. None of the sign-off here should be applied to the unamended files.

## What closes the two remaining objections

### 1. Classical geometry

The [classical appendix](patched/Classical.md) gives a containing family for each geometric structure in the natural module and a separate table for all split dimension-eight classes. This addresses the hypotheses on whole stabilizers in §§13.1, 14.1 and 17–18. The [structural proofs](patched/Certificates.md) include tensor similitudes, subfield scalars, field algebras and torus normalizers.

I used the KL family descriptions as given with explicit KL table references in [Holt–Roney-Dougal for the three other classical types](https://doi.org/10.1112/S1461157000000899) and [their orthogonal paper](https://doi.org/10.1112/S1461157009000035), with the [BHR tables](https://www.cambridge.org/core/books/abs/maximal-subgroups-of-the-lowdimensional-finite-classical-groups/tables/E93516E412E7226B7535F385BED059C1). In particular, the claim rests on the published geometric structures and BHR's convention of splitting some automorphism classes between two entries. The original KL monograph was not independently transcribed in its entirety.

[The classical verifier](patched/verify_classical_inventory.py) read the specified official checkout of ClassicalMaximals 1.4 and compared the projection with the bundled copy. The [ledger](patched/classical_inventory.json) records the branch programs, constructor arguments, source lines, field predicates, class multiplicities in split dimension eight and finite bound checks. It covers 34 geometric functions, 48 distinct constructors and 89 call sites. The independent family index has 59 clauses, including the two linear intersections contained in subspace stabilizers. The 171,392 witness copies are test observations. Exhaustion in unbounded dimensions uses the containing-family proof, including the GM argument at large rank.

Three points deserve attention.

* **Composite tensor bases.** The symplectic and orthogonal GAP functions reject dimensions having more than one distinct prime divisor before trying their tensor exponents. The published family condition \(D=m^t\) is wider. The sole such dimension in the small orthogonal range is \(36=6^2\). Both orthogonal signs and the symplectic tensor form give the same bound \(14434739893361/32770198583503\), strictly above the target. The large-rank argument is independent of this filter. This adds containing cases without asserting that every such stabilizer is maximal.
* **Orthogonal extension forms.** A source comment at `SemilinearMatrixGroups.gi` 931–934 warns about the square-discriminant construction in odd extension-space dimension. Appendix A3 proves that the two conjugate summands are orthogonal by excluding an invariant mixed pairing. Consequently every extension-linear square has reciprocal spectrum on the extension space. This is the precise property needed in §17.2.
* **Triality.** BHR 8.50 and the GAP projection agree, including all spin, twisted-square, twisted-cubic, permutation and fixed exceptions. Removing the unconditional append for each odd prime divisor of the field exponent leaves 38 possible field states. All 38 were reached in 108 field comparisons. The separate prime-divisor loop has no bound on the number of iterations. Counts for \(q=2,3,4,5\) are \(17,27,23,55\). The two smallest groups also have independent fusion coverage.

The 209 small-rank geometric inequalities, including 21 full signed-partition calculations, have minimum \(38890164/140590927\). The 85 bounded-exponent checks and 132 individual fields have minimum \(147/533\). The [independent implementation](patched/logs/independent_audit.txt) agrees. These are minima for the indicated tests only.

### 2. Exceptional inventory

The [exceptional appendix](patched/Exceptional.md) gives the row correspondence and the treatment of central, diagonal and permutation factors. [The verifier](patched/verify_exceptional_inventory.py) reads 182 physical rows from ten tables in [Craven on \(F_4,E_6,{}^2E_6\)](https://arxiv.org/pdf/2103.04869) and [Craven on \(E_7\)](https://arxiv.org/pdf/2201.07081). It matches the physical row keys to the mathematical list before applying an estimate. The PDF columns and source digests are pinned. Other lists are explicit mathematical transcriptions, with sources identified in Appendix B. In particular the low-rank comparison uses the complete BHR listings of Cooperstein and Kleidman, [Wilson's statement of Malle's theorem](https://citeseerx.ist.psu.edu/document?doi=f88aafc7460262afb4a428567092e1344a8288b0&repid=rep1&type=pdf#page=29) and the correction in Craven's Remark 4.11. I did not independently recover a facsimile of every original low-rank article.

The [row ledger](patched/exceptional_inventory.json) contains 1,000 lower-bound entries and 26 outer-only entries, including the five N1 entries for \(G_2\) in characteristic three. Its size includes overchecks, small-table fusions and individual field parameters. It is not a count of conjugacy classes. The lowest bound strictly above the target in this ledger is \(563/2040\) on the \(F_4\) triality row. Rows invoking BF's soluble-stabilizer theorem record the guaranteed target. They do not assert equality.

The important checks are the following.

* A subfield extension inside the simple group contributes the factor specified in Appendix B1. The degree multipliers including the lifted center divide 9 in either \(E_6\) form and 4 in \(E_7\). The square inclusion of the twisted \(E_6\) in the split parent is tested separately. The Ree inclusion in \(F_4(q)\) requires an odd power of two. All three \(\mathrm{PGL}_2(13)\) classes in \({}^2F_4(8)\) pass.
* Rational cycles of components are taken together, including their twists. The order argument cancels the denominator in the triality factor before collecting degrees. The \(D_5,D_8,E_7A_1\) simultaneous tests require the connected rational subgroup and its lift. Appendix C3 supplies precisely this step.
* The \(E_8\) comparison uses eight node deletions, all nineteen sign-expanded subsystem entries and ten torus rows in [LSS Tables 5.1–5.2](https://www.math.uni-bielefeld.de/~baumeist/sommerschule/maxexceptional.pdf), all 112 torus classes as an overcheck, and the full nonmaximal-rank, exotic local, subfield and Borovik alternatives in [Burness–Korhonen](https://arxiv.org/pdf/2503.03423). It retains the characteristic-three \(F_4\) correction and the odd-index rows.
* For \(E_8\) Type V the proof needs an exhaustive upper list. [Burness–Thomas, Theorems 5.1, 7.2 and 7.3](https://arxiv.org/pdf/2005.11553), [Craven on medium rank](https://arxiv.org/pdf/2102.11096) and [Litterick, Theorem 0](https://arxiv.org/pdf/1511.03356) suffice. Each admissible order divides a checked multiple. In particular every prime power from 4 through 2624 is tested for \(L_2\). No elimination based on work in preparation is used. The proof makes no claim to determine all actual embeddings.

## The eight earlier repairs in the merged text

| Repair | Location and disposition |
|---|---|
| \(PSp_4(7)\) in \(L_{24}(2)\) | §9.3 includes the missing automorphism-order comparison. |
| \(A_{11},L_4(4)\) in \(U_{16}(2)\) | §13.2 gives both divisibilities and corrects the dimension-11 list. |
| Cyclotomic indices | §19.2 allows index 10 where necessary and uses dimension-specific exclusions. |
| Small rank and triality | The unitary degree-two convention, \(B_2=C_2\) and all fields for split \(D_4\) are included. |
| Averaging and \(J_1\) | §§20–22 count rationally stable algebraic tori and use the involution centralizer for the Sylow argument. |
| CTblLib | §§2, 16 and the common parser handle quoted brackets and whitespace, check duplicate triples and require exactly one recovered `O7(3)M11` map. |
| Independent Weyl and lattice checks | Appendix C1–C2 and the independent programs verify 60 and 112 Weyl classes, respectively, the lattices and root kernels. |
| Full-stabilizer implications | Appendix C3–C4 proves the normalizer, lift, tensor, field and form statements applied in Appendices A–B. |

## Reproduction and scope of sign-off

Run from the audit directory with the indicated Python and Lean environments.

```powershell
python -B patched\verify_all.py
.\patched\verify_lean.ps1
python -B check_delivery.py
```

| Evidence | Result |
|---|---|
| [Seven base stages](patched/logs/base.json), [eleven original programs](patched/verification.txt), [two further programs](patched/round2-verification.txt) | Every exit 0, including the seven-file, 246-record CHEVIE comparison and the four independent audits |
| [Two final inventory stages](patched/logs/inventory.json) | Both exited 0, including the final 38-state check |
| [Optimization guards](patched/logs/guards.json) | All 31 Python files under `patched` reject `-O`. The separate delivery checker also rejects it. |
| [Integrity checks](patched/logs/integrity.json) | Program and log hashes agree. In-memory deletion of a triality class at 8, the twisted square-subfield row in C 9, or the nonisometric pair constructor triggered rejection in each case. |
| [Lean 4.36.0](patched/lean.log) | Both files exited 0 under `lake env lean -j2`. All seven reports in `Reduction.lean` list exactly `[propext, Classical.choice, Quot.sound]`. |

The common fusion scan found 1,262 maps into 108 simple targets, with 778 maximal-list matches and 896 literal source and target centralizer vectors. The sharp map misses the four classes with centralizers \(50,10,13,13\), of total mass \(1/50+1/10+2/13=89/325\). The proof uses CTblLib's group and map identifications as external data. The mathematical correspondence between printed structures and tests is part of the referee argument. Python checks the extracted data, containment tests and finite inequalities. The Lean flag below concerns the requested reduction and axiom audit. The original conjecture's formal proof remains outside the scope of these Lean files.

[Machine-readable verdict](AUDIT_RESULT.json) · [Merged proof](patched/solution.md) · [Classical log](patched/logs/verify_classical_inventory.txt) · [Exceptional log](patched/logs/verify_exceptional_inventory.txt)

