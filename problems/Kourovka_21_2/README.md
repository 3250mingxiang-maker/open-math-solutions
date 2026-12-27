# Kourovka Notebook Problem 21.2 (M. Amiri, 2026)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25679447.svg)](https://doi.org/10.5281/zenodo.25679447)

- **Author:** Bohao Xue (Zhejiang University)
- **Preprint (Zenodo):** [https://doi.org/10.5281/zenodo.25679447](https://doi.org/10.5281/zenodo.25679447) (Concept DOI: `10.5281/zenodo.25679446`)
- **PDF & arXiv Source:** [`preprint/kourovka_21_2_preprint.pdf`](preprint/kourovka_21_2_preprint.pdf) | [`preprint/kourovka_21_2_arxiv_src.tar.gz`](preprint/kourovka_21_2_arxiv_src.tar.gz)

## Problem Statement

> Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a bijection $f : G \to S$ such that $|x|$ divides $|f(x)|$ for all $x \in G$. Must $G$ necessarily be simple?

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51), Problem 21.2); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/21_2.lean).

## Result & Verification Scope

We present a **computer-assisted affirmative proof** (answering **yes**: $G$ must be simple) based on the Classification of Finite Simple Groups (CFSG), published finite-group structure theorems, exact integer arithmetic sieves, and character-table data from GAP CTblLib 1.3.11.

### Honest Scope & Boundaries
- **General theorem (CFSG + Computer-Assisted Proof):** Proved in [`proof/solution.md`](proof/solution.md) together with supporting appendices [`proof/lemmas.md`](proof/lemmas.md), [`proof/families.md`](proof/families.md), [`proof/large_rank.md`](proof/large_rank.md), [`proof/two_levels.md`](proof/two_levels.md), [`proof/last_rows.md`](proof/last_rows.md), [`proof/supplement.md`](proof/supplement.md), and [`proof/last_survivors.md`](proof/last_survivors.md).
- **Lean 4 Kernel Verification (Partial):** Because CFSG is not yet formalized in Mathlib 4, the full classification proof is **not** formalized in Lean 4. However, the foundational structural reductions and concrete cases — including the Hall-marriage criterion, spectrum inclusion, quotient counting inequality, prime-power kernel bound, Sylow normality transfer, prime-order groups, all simple targets of order 60, and the isolated-prime non-splitting lemma — are **100% kernel-verified in Lean 4.36.0** with zero `sorry` and only standard axioms `[propext, Classical.choice, Quot.sound]` (see [`lean/partial.lean`](lean/partial.lean) and [`lean/IsolatedPrime.lean`](lean/IsolatedPrime.lean)).
- **Double-Blind Adversarial Audit:** The initial proof underwent **two independent adversarial referee passes** ([Round 1 Report](audit/REFEREE_REPORT_round1.md), [Round 2 Report](audit/REFEREE_REPORT_round2.md)), which identified and repaired 7 subtle defects across external theorem hypotheses, classical coclique bounds, twisted field exponents, and lifting factors. Both independent Python verification suites (`verify_all.py` and the zero-shared-code `independent_audit.py`) agree byte-for-byte across all 8 generated datasets, including recursive Lucas/Pocklington primality certificates and all 86 final distinct pairs.

### AI Assistance Disclosure
The initial candidate proof, computational verifiers, Lean 4 partial formalizations, and both independent adversarial referee audits were produced using AI (`gpt-6.3-astra`) under human/orchestrator supervision, with all computational claims and Lean 4 declarations mechanically verified deterministically. Human group-theory community scrutiny and feedback are warmly welcomed!

## Directory Layout
- [`proof/`](proof/) — Final twice-refereed proof manuscript and all supporting appendices.
- [`lean/`](lean/) — Lean 4.36.0 formalization of foundational lemmas, order-60 case, isolated-prime lemma, and `#print axioms` logs.
- [`verify/`](verify/) — Original verification suite (`verify_all.py`) and zero-shared-code independent verifier (`independent_audit.py`).
- [`audit/`](audit/) — Full line-by-line Round 1 & Round 2 adversarial referee reports and JSON verdicts.

## Reproducing the Computations

1. Download **GAP CTblLib 1.3.11** from the official RWTH Aachen mirror into `verify/ctbllib.tar.gz`:
   - URL: `https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz`
   - Expected SHA-256: `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`
2. Run the verification suite (Python 3.12+, `sympy`, `networkx`):
   ```bash
   cd verify
   python -B verify_all.py
   ```
3. To re-check the Lean 4 partial formalizations inside a built checkout of `google-deepmind/formal-conjectures` (Lean `v4.36.0`):
   ```bash
   lake env lean /path/to/lean/partial.lean
   lake env lean /path/to/lean/IsolatedPrime.lean
   ```
