# Kourovka Notebook Problem 21.25 (T. Breuer & R. M. Guralnick / T. C. Burness)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25687670.svg)](https://doi.org/10.5281/zenodo.25687670) ([https://zenodo.org/records/25687670](https://zenodo.org/records/25687670))
- **PDF Preprint & arXiv Source:** [`preprint/kourovka_21_25_preprint.pdf`](preprint/kourovka_21_25_preprint.pdf) | [`preprint/kourovka_21_25_arxiv_src.tar.gz`](preprint/kourovka_21_25_arxiv_src.tar.gz)

## Problem Statement

> Let $G$ be a finite simple group and let $p_1, p_2$ be any (not necessarily distinct) prime divisors of $|G|$. Can we always find Sylow $p_i$-subgroups $H_i$ such that $G = \langle H_1, H_2 \rangle$?

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51), Problem 21.25); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/21_25.lean).

## Result & Verification Scope

We present a **computer-assisted affirmative proof** (answering **yes**, resolving the open equal-prime case $p_1 = p_2$ uniformly alongside $p_1 \ne p_2$) based on CFSG, published subgroup-structure results, first-principles $\mathcal{C}_7$ twisted tensor-product stabilizer bounds ($3\sigma a(n)$), exact computational certificates across 322 models (76,969 model–prime-pair cases including 4,158 diagonal cases), machine-authenticated GAP `ClassicalMaximals 1.4` and GAP `CTblLib 1.3.11` maximal subgroup inventories, and 32 Lean 4.36.0 kernel-verified auxiliary theorems.

### Honest Scope & Boundaries
- **Full Theorem (CFSG + Computer-Assisted Proof):** Proved across all 21 chapters in [`proof/`](proof/) and compiled into [`preprint/kourovka_21_25_preprint.pdf`](preprint/kourovka_21_25_preprint.pdf).
- **Lean 4 Kernel Verification (Partial):** Because CFSG is not yet formalized in Mathlib 4, the unrestricted theorem is **not** formalized in Lean 4. Eight Lean 4.36.0 files in [`lean/`](lean/) kernel-verify 32 distinct auxiliary theorems (49 `#print axioms` reports, all `[propext, Classical.choice, Quot.sound]`, zero `sorry`).
- **Four-Round Independent Adversarial Audit:** Passed 4 independent adversarial auditing & authentication passes (catching and repairing 15+ local defects, numerical bounds, and table discrepancies; final verdict `VERIFIED_AFTER_FIXES`, `fatal_flaws: []`, `remaining_gaps: []`, `citation_audit_passed: true`, `code_audit_passed: true`, `lean_audit_passed: true`).
- **AI Assistance Disclosure:** The initial proof, verifiers, Lean 4 partial formalizations, and four rounds of independent adversarial auditing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with all numerical certificates and Lean 4 declarations deterministically verified.

## Reproducing the Computations
1. Place official `ClassicalMaximals-1.4.zip` and `ctbllib-1.3.11.tar.gz` (SHA-256 `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`) in `verify/sources/`.
2. Run `python -B verify.py` and `python -B verify_bhrd_atlas.py` inside `verify/`.
3. Check the 8 Lean 4 files in `lean/` against a built checkout of `google-deepmind/formal-conjectures` (`v4.36.0`) via `lake env lean`.
