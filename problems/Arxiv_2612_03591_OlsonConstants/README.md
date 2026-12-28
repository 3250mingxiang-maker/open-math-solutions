# Erdős $\sqrt{2|G|}$ Threshold & Subocz Olson Constant Conjectures (`arXiv:2612.03591`)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25722614.svg)](https://doi.org/10.5281/zenodo.25722614) ([zenodo.org/records/25722614](https://zenodo.org/records/25722614))
- **PDF Preprint & arXiv Source:** [`preprint/arxiv_2612_03591_preprint.pdf`](preprint/arxiv_2612_03591_preprint.pdf) | [`preprint/arxiv_2612_03591_arxiv_src.tar.gz`](preprint/arxiv_2612_03591_arxiv_src.tar.gz)

## Problem Statements

For a finite abelian group $G$, a subset $A \subseteq G$ is *zero-sum free* if no nonempty subset of $A$ sums to $0$. The *Olson constant* $\mathrm{Ol}(G)$ is the least positive integer $k$ such that every $k$-element subset of $G$ contains a nonempty zero-sum subset.

1. **Erdős Threshold Conjecture:** Every subset $A \subseteq G$ with $|A| \ge \sqrt{2|G|}$ contains a nonempty zero-sum subset (equivalently, every zero-sum free subset satisfies $|A|^2 < 2|G|$).
2. **Subocz Conjecture (2000):** Among finite abelian groups of the same order $n = |G|$, the cyclic group $C_n$ maximizes the Olson constant: $\mathrm{Ol}(G) \le \mathrm{Ol}(C_n)$.

- **Reference:** Dongchun Han, Chao Liu, and Qinghai Zhong, *Zero-Sum Free Subset Sums and Olson Constants* ([arXiv:2612.03591](https://arxiv.org/abs/2612.03591)), which proved both conjectures for sufficiently large $|G|$; formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2612.03591/OlsonConstants.lean).

## Result & Verification Scope

We resolve **both conjectures for all finite abelian groups** (plus an exact formula for $\mathrm{Ol}(C_n)$ for every $n \ge 1$, and strict inequality $\mathrm{Ol}(G) < \mathrm{Ol}(C_n)$ for all noncyclic groups of odd order $25T_s$, $s \ge 1$).

### Honest Scope & Boundaries
- **Full Proof (Analytic + Exact Finite Computations + Lean 4):** Complete monograph compiled in [`preprint/arxiv_2612_03591_preprint.pdf`](preprint/arxiv_2612_03591_preprint.pdf) from [`package/solution.md`](package/solution.md) and 9 technical chapters (`finite.md`, `projection.md`, `involutions.md`, `effective.md`, `descent.md`, `cubes.md`, `quotient_exact.md`, `leading.md`, `formal.md`).
- **Lean 4.36.0 Kernel Verification (530 Modules, 2,274 Theorem Reports):** All **530 Lean 4.36.0 proof modules** in [`package/`](package/) were freshly compiled from scratch on Linux `x86_64` (exact Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, specification SHA-256 `0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f`), verifying all **2,274** `#print axioms` reports with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - **Unconditional Lean 4 ranges:** Both conjectures are proved unconditionally in Lean 4 for **all finite abelian groups of order $n \le 79$** (`Through79.lean`) and **all orders $n \ge 4{,}558$** (`SharpProof.lean`), together with uniform asymptotic bounds (`leading.md`) and prime-product families ($3p, 4p, 5p, 7p, C_2^r \times C_3$, etc.).
  - **Conditional Universal Lean 4 Wrappers:** `conditional_erdos_olson_threshold` and `conditional_subocz_conjecture` in [`package/FiniteInputs.lean`](package/FiniteInputs.lean) explicitly take `RangeExcluded 80 323` and `RangeExcluded 324 4557` as hypotheses. No claim of an unconditional end-to-end Lean formalization of the intermediate range $80 \le n \le 4{,}557$ is made.
- **Independent Finite Verification ($9{,}964 / 9{,}964$ Group Types for $n \le 4{,}557$):** Across two rounds of independent blind adversarial refereeing ([`audit/REFEREE_REPORT_round2.md`](audit/REFEREE_REPORT_round2.md), [`audit/ANALYTIC_AUDIT_round2.md`](audit/ANALYTIC_AUDIT_round2.md), [`audit/AUDIT_RESULT_round2_final.json`](audit/AUDIT_RESULT_round2_final.json)), all **9,964** abelian isomorphism types through order 4,557 were independently discharged under a conservative completion rule: all 643 direct types ($n \le 323$, including 188 dual-traversal independent checks totaling $4.675 \times 10^{12}$ extension trials, 247 small CPU checks, and 38 exact prime-kernel quotient proofs), all 3,473 projection exclusions, all 19,237 arithmetic descent chains (187,149 steps, 15,483 interval tests), all 162 initial-selection stages across 111 conditional groups, all 3 range joins (`79/80`, `323/324`, `4557/4558`), and 70+ negative mutation controls.
- **Portable CPU Reproducibility:** The entire self-contained verification package (595 files, `MANIFEST.sha256` verified) is included under [`package/`](package/) — see [`package/README.md`](package/README.md) for exact reproduction commands (`python3 -B verify_lean.py --audit-log`, `python3 -B replay.py --full --workers 1`).
- **AI Assistance Disclosure:** The proof, computational verifiers, Lean 4 formalizations, and two rounds of independent blind adversarial refereeing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with every numerical certificate, mutation control, and Lean 4.36.0 proof module deterministically verified.
