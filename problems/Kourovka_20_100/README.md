# Kourovka Notebook Problem 20.100 (Z.-W. Sun, 2018)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25760487.svg)](https://doi.org/10.5281/zenodo.25760487) ([Record `25760487`](https://zenodo.org/records/25760487); Concept DOI `10.5281/zenodo.25760486`)
- **PDF Preprint & arXiv Source:** [`preprint/kourovka_20_100_preprint.pdf`](preprint/kourovka_20_100_preprint.pdf) | [`preprint/kourovka_20_100_arxiv_src.tar.gz`](preprint/kourovka_20_100_arxiv_src.tar.gz)

## Problem Statement

> Let $n$ be a positive integer, and let $G$ be a group containing no elements of order among $2, \ldots, n+1$. Then, for any $A \subseteq G$ with $|A| = n$, we may write $A = \{a_1, \ldots, a_n\}$ with $a_1, a_2^2, \ldots, a_n^n$ pairwise distinct.

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52), Problem 20.100); Z.-W. Sun, *On permutations of $\{1,\ldots,n\}$ and related topics* ([arXiv:1811.10503](https://arxiv.org/abs/1811.10503), Conjecture 4.1); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_100.lean).

## Result & Honest Verification Scope

We resolve **Sun's conjecture / Kourovka Problem 20.100 affirmatively for all positive integers $n$ and all admissible groups $G$** (finite or infinite, abelian or nonabelian).

- **Proof Architecture ([`package/solution.md`](package/solution.md) & [`package/solution_38.md`](package/solution_38.md)):**
  - Group-theoretic reduction eliminating all multi-generator-class configurations and reducing the unrestricted group statement to a single cyclic group of prime order $p > n+1$ with exact positions $1, \ldots, n$.
  - Effective dense matching & absorbing theorem for large $n$ and dense regimes, plus layered walk comparisons, Fourier power-sum bounds, and exact C/Python/GMP arithmetic certificates covering the entire intervening range (zero parameter range left open).
- **Lean 4.36.0 Verification (Auxiliary, Not End-to-End):** Eight Lean 4.36.0 proof modules in [`package/`](package/) (`Partial.lean`, `OnePair.lean`, `Sections.lean`, `Shift.lean`, `Middle.lean`, `Absorb.lean`, `Grow.lean`, `Flow.lean`) compile cleanly with **82 named proofs** (48 supplied axiom reports, zero `sorry`, only standard axioms `[propext, Classical.choice, Quot.sound]` or none). The official statement is preserved as `original.lean.txt` outside the proof build; no claim of an unconditional end-to-end Lean formalization is made.
- **Two-Round Independent Blind Adversarial Auditing ([`audit/`](audit/)):** Passed two independent blind adversarial referee rounds (`fatal_flaws: []`, `remaining_gaps: []`, `citation_audit_passed: true`, `code_audit_passed: true`, `lean_audit_passed: true`); Round 1 caught and fixed a $k=2$ counterexample in an auxiliary lifting lemma (`k >= 3` restriction + explicit `{1, t}` handling), and Round 2 required zero mathematical or numerical repairs while confirming both full arithmetic replays and all 17 negative mutation controls.
- **AI Assistance Disclosure:** The proof, exact C/Python/GMP verifiers, auxiliary Lean 4.36.0 modules, and two rounds of independent blind adversarial refereeing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration and deterministically verified.
