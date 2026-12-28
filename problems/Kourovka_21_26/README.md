# Kourovka Notebook Problem 21.26 (F. Lisi & L. Sabatini / T. C. Burness)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25714410.svg)](https://doi.org/10.5281/zenodo.25714410) ([https://zenodo.org/records/25714410](https://zenodo.org/records/25714410))
- **PDF Preprint & arXiv Source:** [`preprint/kourovka_21_26_preprint.pdf`](preprint/kourovka_21_26_preprint.pdf) | [`preprint/kourovka_21_26_arxiv_src.tar.gz`](preprint/kourovka_21_26_arxiv_src.tar.gz)

## Problem Statement

> Let $G$ be a non-trivial finite group and let $p_1, \dots, p_k$ be the distinct prime divisors of $|G|$. For each $i$, let $H_i$ be a Sylow $p_i$-subgroup of $G$. Is it true that there exists an element $x \in G$ such that for all $i$ the subgroup $H_i \cap H_i^x$ is inclusion-minimal in $\{H_i \cap H_i^g : g \in G\}$?

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52), Problem 21.26); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/21_26.lean).

## Result & Verification Scope

We present a **computer-assisted affirmative proof** (answering **yes** for all non-trivial finite groups) building on CFSG, an inductive reduction with prescribed odd-prime targets and auxiliary $A_5$-power point-stabilizer minimization at $p=2$, local solvable and linear-representation selections (including unbounded solvable degree-$8$ actions over $\mathbb{F}_5$), exact Python/C/GAP 4.16.1 (`CTblLib 1.3.11`) computations covering 47 non-line simple socles, 17 sporadic socles (including the Monster), and 249 negative mutation controls, plus 56 Lean 4.36.0 proof modules containing 1,600 kernel-verified declarations.

### Honest Scope & Boundaries
- **Full Theorem (CFSG + Computer-Assisted Proof):** Proved across 135 sections in [`proof/solution.md`](proof/solution.md) and compiled into [`preprint/kourovka_21_26_preprint.pdf`](preprint/kourovka_21_26_preprint.pdf).
- **Lean 4 Kernel Verification (Partial):** Because CFSG and the general linear/simple inputs remain outside Mathlib 4, the unrestricted theorem is **not** unconditionally formalized in Lean 4. Fifty-six Lean 4.36.0 proof modules in [`lean/`](lean/) kernel-verify 1,600 declarations (conditional reductions, unbounded `FiveSeries` and `OddSeries` theorems, and the unbounded solvable degree-$8$ test over $\mathbb{F}_5$, zero `sorry`, only standard axioms `[propext, Classical.choice, Quot.sound]` or subsets thereof).
- **Two-Round Independent Blind Adversarial Audit:** Passed two independent blind adversarial referee passes (fixing CRLF GAP reader bugs, making unitary coordinate conventions and twisting automorphisms explicit, replaying all 56 Lean modules & 1,600 declarations freshly, and running 249+ negative mutation tests; final verdict `VERIFIED_AFTER_FIXES`, `fatal_flaws: []`, `remaining_gaps: []`, `citation_audit_passed: true`, `code_audit_passed: true`, `lean_audit_passed: true`).
- **AI Assistance Disclosure:** The proof, computational verifiers, partial Lean 4 formalizations, and two rounds of independent blind adversarial refereeing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with all numerical certificates, GAP replays, mutation tests, and Lean 4 declarations deterministically verified.
