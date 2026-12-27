# Kourovka Notebook Problem 21.28 (T. C. Burness & M. Fusari)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25688724.svg)](https://doi.org/10.5281/zenodo.25688724) ([https://zenodo.org/records/25688724](https://zenodo.org/records/25688724))
- **PDF Preprint & arXiv Source:** [`preprint/kourovka_21_28_preprint.pdf`](preprint/kourovka_21_28_preprint.pdf) | [`preprint/kourovka_21_28_arxiv_src.tar.gz`](preprint/kourovka_21_28_arxiv_src.tar.gz)

## Problem Statement

> Let $G$ be a finite simple transitive permutation group and let $\delta(G)$ be the proportion of derangements in $G$. Is it true that $\delta(G) \ge 89/325$?

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52), Problem 21.28); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/21_28.lean).

## Result & Verification Scope

We present a **computer-assisted affirmative proof** (answering **yes**, with equality attained by the Tits simple group ${}^2F_4(2)'$ acting on $2925$ points via $1/50 + 1/10 + 2/13 = 89/325$) based on CFSG, published maximal-subgroup classifications, character-table fusion scans in GAP `CTblLib 1.3.11` (1,262 maps into 108 simple targets), machine-authenticated classical inventories covering all 89 geometric call sites of GAP `ClassicalMaximals 1.4` and all 38 split-$D_4$ field states, exceptional inventories pinned to all 182 physical rows of Craven's $F_4, E_6, {}^2E_6, E_7$ tables plus $E_8$ subsystem and Type V bounds (414 independent $\mathrm{PSL}_2$ checks), and Lean 4.36.0 kernel-verified reduction and supporting lemmas.

### Honest Scope & Boundaries
- **Full Theorem (CFSG + Computer-Assisted Proof):** Proved across the main manuscript and three technical appendices in [`proof/`](proof/) and compiled into [`preprint/kourovka_21_28_preprint.pdf`](preprint/kourovka_21_28_preprint.pdf).
- **Lean 4 Kernel Verification (Partial):** Because CFSG is not yet formalized in Mathlib 4, the unrestricted theorem is **not** formalized in Lean 4. [`lean/Reduction.lean`](lean/Reduction.lean) and [`lean/TorusBridge.lean`](lean/TorusBridge.lean) kernel-verify the exact reduction to nonabelian maximal subgroups, class-mass certificates, and torus-averaging bridge in Lean 4.36.0 (13 `#print axioms` reports, zero `sorry`, only standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Three-Round Independent Adversarial Audit:** Passed 3 independent adversarial auditing & source-authentication passes (catching and repairing 16+ defects, citation scopes, and source-parser edge cases, plus 5 negative mutation tests; final verdict `VERIFIED_AFTER_FIXES`, `fatal_flaws: []`, `remaining_gaps: []`, `citation_audit_passed: true`, `code_audit_passed: true`, `lean_audit_passed: true`).
- **AI Assistance Disclosure:** The initial proof, verifiers, Lean 4 partial formalizations, and three rounds of independent adversarial auditing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with all numerical certificates, negative mutation tests, and Lean 4 declarations deterministically verified.
