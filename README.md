# Open Math Solutions

Verified proofs, counterexamples, and reproducible computational / Lean 4 verification suites for open mathematical conjectures from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), *The Kourovka Notebook*, *OEIS*, and *Erdős Problems*.

Every entry published here has passed:
1. Live literature & GitHub PR/Issue deduplication prior to solving and prior to publication.
2. Deterministic machine verification (Lean 4 kernel checks with `#print axioms` auditing zero `sorry`/custom axioms, and/or zero-shared-code independent exact-arithmetic verification).
3. Multi-round adversarial referee auditing with full disclosure of verification boundaries and AI assistance.

## Published Entries

| Problem | Source | Answer | Proof & Verification Scope | Audits |
|---|---|---|---|---|
| [Kourovka Problem 21.2](problems/Kourovka_21_2/) | Kourovka Notebook (21st ed., M. Amiri, 2026) | **Yes** ($G$ must be simple) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25679447.svg)](https://doi.org/10.5281/zenodo.25679447) CFSG + computer-assisted proof (two independent Python exact verifiers, GAP CTblLib 1.3.11) + Lean 4.36.0 kernel verification of 9 foundational & order-60 lemmas | 2 independent adversarial referee passes (`fatal_flaws: 0`, `remaining_gaps: 0`) |
| [Kourovka Problem 21.25](problems/Kourovka_21_25/) | Kourovka Notebook (21st ed., T. Breuer & R. M. Guralnick / T. C. Burness, 2026) | **Yes** ($G = \langle H_1, H_2 \rangle$ for all $p_1, p_2 \mid |G|$) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25687670.svg)](https://doi.org/10.5281/zenodo.25687670) CFSG + computer-assisted proof (24 Python jobs, 76,969 witnesses, machine-verified GAP `ClassicalMaximals 1.4` & `CTblLib 1.3.11`) + Lean 4.36.0 kernel verification of 32 auxiliary theorems | 4 independent adversarial referee & authentication passes (`fatal_flaws: 0`, `remaining_gaps: 0`) |
| [Kourovka Problem 21.28](problems/Kourovka_21_28/) | Kourovka Notebook (21st ed., T. C. Burness & M. Fusari, 2026) | **Yes** ($\delta(G) \ge 89/325$, sharp for ${}^2F_4(2)'$) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25688724.svg)](https://doi.org/10.5281/zenodo.25688724) CFSG + computer-assisted proof (GAP `ClassicalMaximals 1.4` 89 sites, Craven 182 rows, `CTblLib 1.3.11` 1,262 maps, 5 negative tests) + Lean 4.36.0 reduction & torus bridge | 3 independent adversarial referee & authentication passes (`fatal_flaws: 0`, `remaining_gaps: 0`) |
| [Kourovka Problem 21.26](problems/Kourovka_21_26/) | Kourovka Notebook (21st ed., F. Lisi & L. Sabatini / T. C. Burness, 2026) | **Yes** (simultaneous inclusion-minimal Sylow intersections for all finite groups) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25714410.svg)](https://doi.org/10.5281/zenodo.25714410) CFSG + computer-assisted proof (Python/C/GAP 4.16.1 `CTblLib 1.3.11`, 47 simple + 17 sporadic socles, 249 mutation controls) + Lean 4.36.0 kernel verification of 56 modules / 1,600 declarations | 2 independent blind adversarial referee passes (`fatal_flaws: 0`, `remaining_gaps: 0`) |
