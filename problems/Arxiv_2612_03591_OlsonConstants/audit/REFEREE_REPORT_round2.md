# Independent referee report, Round 2

**GAPS_REMAIN** · Evidence snapshot 2026-12-28T22:01:57+08:00

The new checks have discharged 9,964 of 9,964 finite types under the conservative completion rule and verified 131 of 530 fresh Lean invocations. The analytic audit found no fatal defect after the stated clarifications. I withhold a publication recommendation while the listed checks are outstanding. The two universal Lean statements remain conditional on external finite inputs.

## Disposition of the four Round 1 gaps

| Check | New evidence | Required |
|---|---:|---:|
| Separate kernel invocations | 131 | 530 |
| Axiom reports in those runs | 649 | 2,274 |
| Previously unresolved direct exclusions | 142 | 142 |
| All direct types | 643 | 643 |
| Second device traversal | 188 | 188 |
| Projection exclusions in the middle interval | 3,473 | 3,473 |
| Arithmetic chains | 19,237 | 19,237 |
| Steps in fully recorded chains | 187,149 | 187,149 |
| Numerical initial-selection stages | 162 | 162 |
| Groups with all initial-selection checks | 111 | 111 |
| Finite types credited under the completion rule | 9,964 | 9,964 |

### Corrections and completed checks

- Gave the equality-case proof for the fixed-count restricted-sum exception.
- Made the minimal-lift generation, prefix reordering, wraparound and restoration endpoints explicit.
- Separated the original open specification from the 530 proof modules and provided a portable CPU-only verification package.
- All 142 outstanding direct exclusions have fresh exact checks across the 48 orders.
- Independently checked all 643 direct types at their required targets or stronger.
- Replayed all 162 required initial-selection stages and checked the three rank exclusions.
- Recomputed all 19,237 paths, including 187,149 steps and 15,483 interval tests, and checked the nine corruptions.

### Open checks

- Fresh literal Lean replay has 131/530 passing modules and 649/2,274 reports. Saved reports do not fill this gap.

I found no counterexample, missing invariant-factor type, or demonstrated unsound pruning rule. The status of a running check is unknown. The [machine verdict](AUDIT_RESULT.json) uses that distinction. The [original status](evidence/run_status.json) and [original route list](evidence/alternate_routes.json) are Round 1 snapshots.

## 1. What is being proved

The [official statement](patched/specification/OlsonConstants.lean.txt) asks whether every free set satisfies the strict square bound and whether the cyclic group maximizes the Olson constant at each order. In the convention of the statement the Olson constant is one more than the largest free cardinality. I compared the API and both full conclusion types with the original checkout, after LF normalization. The specification has its own open declarations. They are excluded from the proof-file inventory and kept as text.

The proof uses the cyclic constructions, a disjoint finite census, and a large-set argument. The exact integer cutoff is the floor of the square root of 2n−1. The odd-order improvement and its order-five exception require separate handling. In particular at 4,558 the square bound first needs size 96. For the odd improvement the first possible order is 4,559, where the triangular number at 95 equals 4,560. See [the last join](ANALYTIC_AUDIT.md#c-restoration-saturation-and-the-last-joins).

The formal declarations in [FiniteInputs.lean](patched/FiniteInputs.lean) take RangeExcluded 80 323 and RangeExcluded 324 4557. These hypotheses remain visible even when every reported dependency is standard. The independent finite and analytic proof is indispensable. No claim of an unconditional end-to-end Lean proof is justified by this submission.

## 2. Formal evidence

The literal build uses [lean_audit.py](lean_audit.py) with fresh [lean-objects](lean-objects), reading each original source from the cloud candidate and invoking `lake env lean -j2` in the official checkout. Each successful invocation produces a raw log, an object and a receipt containing the exact command, return code, time, and hashes. [fresh_check.py](fresh_check.py) recomputes those hashes and checks the preceding imports, requested names, namespace, declaration inventory, dependency sets and count. There is no batched-build credit. See [the status](evidence/lean_status.json) and [raw run history](evidence/literal.log).

| Endpoint | Fresh reports with exit code zero |
|---|---:|
| Conclusion | 4 |
| Through79 | pending |
| SharpProof | pending |
| FiniteInputs | pending |

Lean is 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The checkout is `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` and mathlib is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The normalized statement digest is `0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f`.

I checked all 530 original proof sources against the patch and scanned for admissions, native decisions, custom axiom declarations and trust bypasses. The complete earlier transcript has 1,630 reports using the full standard triple, 465 using only propext, 104 using propext and Quot.sound, and 75 using no axioms. Fresh dependency sets must also agree theorem by theorem. The distributed transcript is still the earlier archive. It is used only for comparison.

## 3. Direct exclusions

The independent type generator uses prime partitions and reassembles padded elementary divisors. All 4,557 cyclic and 5,407 noncyclic types are present once. The ranges contain 140, 503 and 9,321 types. All 21 stricter noncyclic targets at ten orders and all three joins survived the mutation tests. The [census](evidence/independent.json) also checks 4,559 cyclic constructions including boundary controls and 372 recorded maximum witnesses.

| Direct method | Groups credited |
|---|---:|
| direct formula balance | 1 |
| direct formula binary-field | 2 |
| direct formula cover | 8 |
| direct formula field | 3 |
| direct formula generators | 15 |
| direct formula parity | 1 |
| direct formula prime | 138 |
| direct formula switch | 2 |
| independent device search | 188 |
| independent small search | 247 |
| prime-kernel enumeration | 38 |

The small check covers 247 groups through 128, using 92,408 initial triples and 1,119,511,434 extension trials. It gives stronger exclusions for 37 groups. A separate uniform small-kernel run covered 241 groups of orders 6–128 and 784,838,671 trials. A direct enumeration of 56,125,098 free sets through 48 matched 82 maxima. See [small CPU log](evidence/small.log) and [portable replay](evidence/portable_check.log).

The new [prime-kernel proof](patched/quotient_exact.md) closes 31 of the outstanding 142, including C195. It also rechecks seven earlier special cases, including C323. The marked ordinary count vector is distinguished, and parity corrections in the span of the occupied involution rows never create spurious ties. The proof is valid for a nonsplit extension. A cap or a low score remains inconclusive. All 38 selected exclusions passed, and a literal oracle agreed on 210 small problems, 54 positive and 156 inconclusive. See [controls](evidence/qcheck.log), [all quotient attempts](evidence/quotients.jsonl) and [other direct routes](evidence/other_routes.json).

The [independent device argument](gpu_audit.md) proves completeness of the sign, orbit, support, population and ordering tests. It includes individual translation checks at every label and position, same-group negative controls, and a retry rule that discards incomplete batches. The completed device rows contain 4,675,464,975,181 extension trials. This GPU computation is audit evidence only. The [distribution](patched/README.md) is reproducible entirely on CPU. The device arrays occupy 1,024,549,008 bytes, below the requested memory limit. CPU work was restricted to two execution slots with the requested thread settings.

The separate [CPU cross-check](evidence/cpu_cross.jsonl) has 99 completed groups above 128, of which 99 are on the original gap list. The original count matched in 99 of these groups. Only equality of the mathematical exclusion is required across different search orders. The CPU cross-check is supplementary. A group is counted only once.

The [second traversal](gpu_second.py) changes sign representatives, ordering, the pair-orbit implementation, word extraction and the unique-representation test. It shares the bounded host buffer manager. It independently checks every future-size lookup. It has verified 188 groups including 111 from the original list. The number of distinct trial vectors relative to the first run is 188. See [the second ledger](evidence/device_cross.jsonl) and [alternate kernel](cross/gpu_rows.cu).

The unclosed entries in the original 142 are none.

## 4. Middle interval and analytic details

The [complete manual audit](ANALYTIC_AUDIT.md) follows the minimum-cost normalization, support and wraparound estimates, lifted word and moment refinements, double-representation occupancy, and restoration and saturation proofs. The sharpest restricted-sum exception used by the code required an equality argument beyond the nearby elementary estimate. I supplied that argument in [descent.md](patched/descent.md). I checked both the empty-interval convention and equality at adjacent translates. The saturation proof at order five forces a cyclic extension by a nonzero multiple of the lifted generator, without a splitting assumption.

[The independent row oracle](row_oracle.py) checked 363,046 height or count entries, including 13,326 single-row sets, 6,579 normalized configurations and 22,100 two-row configurations. [Lift checks](evidence/extra.log) considered 50,475 symmetric sets with 384,080 word checks on generating examples. [The rational Fourier check](evidence/fourier.json) recomputed 4,159 steps over 313 rows and 1,878 cells. The smallest checked margin was 1/500,000 in both versions. The large-set arithmetic verifier checked 386,253 kernel and rectangle cases and rejected eight mutations.

[The descent replay](evidence/arithmetic.log) reads the exact uncompressed certificate of digest `e2517930fe6e5bb2266aa151c5470c7e8da83011f021ef836bea15656d59bbb4`. Its independent checker verified the 15,483 rectangles before following the paths. There are 1,882 unconditional and 51 conditional numerical claims. The graph audit separately counts 153,829 steps using radii greater than one. Passed all nine certificate corruptions and verified the ordinary and conditional coverage joins.

For the 111 group-specific initial selections, the bounds 32, 49, 52 and 54 occur 57, 24, 25 and 5 times. Three stages follow from rank. The [independent ledger](evidence/anchor_replay.jsonl) covers 16,531,275 triples and 7,810,505,168 five-axis lists so far. Individual stage success is joined by exact group, cardinality, benefit, stage, source digest and return code. A matching exponent alone is insufficient.

[The joined ledger](evidence/round2_coverage.jsonl) credits all 3,473 independently checked projection rows. It withholds the 5,737 ordinary and 111 conditional descent rows until the full arithmetic check passes. Conditional rows additionally need all group-specific initial selections. The [progress record](evidence/progress.json) lists outstanding jobs. This conservative rule avoids inferring a complete theorem from a correct path graph.

## 5. Citations and adversarial checks

I retained the positive citation finding after checking the relevant primary statements. The [Olson-constants paper, Lemma 2.8](https://arxiv.org/pdf/2612.03591v2) gives the stabilizer form used for sumsets. [Balandraud, Girard, Griffiths and Hamidoune, Theorems 3.1–3.2](https://arxiv.org/pdf/1112.1929v1) give the progression and restricted-sum statements with their hypotheses. [Alon's grid theorem](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf) supports the polynomial method. The finite search checks its intermediate cardinality profile as part of the search. It does not assume the numerical threshold from [Liu's Appendix A](https://arxiv.org/pdf/2610.38373v2) or either conjecture.

The [census attacks](evidence/independent.json) rejected all 14 changes. The joins rejected ten, projection six, the independent witness check eight and the rational Fourier replay three. Native and scalar CPU controls rejected 304 deliberately false upper exclusions and four damaged profiles. Fixed-size tests had 548 decisions, 240 positive witnesses and six detected bad profiles. The [package tests](evidence/package_checks.json) rejected 16 Lean source and transcript mutations, and [the ledger tests](evidence/ledger_rejections.json) rejected 26 corrupt records. These suites overlap in purpose and their counts are not combined into a single confidence score.

## 6. Distribution and reproducibility

[The guide](patched/README.md) lists the CPU and Lean commands. The portable verifier locates the selected checkout, checks the official API and theorem conclusions, builds each source separately and audits the transcript. The earlier unshipped accelerator source is unnecessary. The release includes the search engines, exact checkers, data, original proof modules and the reference statement as text. [The manifest](patched/MANIFEST.sha256) covers the distributed bytes. The package audit resolved all 975 local Markdown links.

For the isolated audit use [the run guide](RUNBOOK.md). The counters and conclusions in this report are based on completed evidence at the snapshot time.
