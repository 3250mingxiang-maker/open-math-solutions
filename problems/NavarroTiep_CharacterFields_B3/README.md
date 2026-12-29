# Navarro–Tiep Conjecture B3 on Character Fields of $p'$-Degree Characters

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25760134.svg)](https://doi.org/10.5281/zenodo.25760134) ([Record `25760134`](https://zenodo.org/records/25760134); Concept DOI `10.5281/zenodo.25760133`)
- **PDF Preprint & arXiv Source:** [`preprint/navarro_tiep_b3_preprint.pdf`](preprint/navarro_tiep_b3_preprint.pdf) | [`preprint/navarro_tiep_b3_arxiv_src.tar.gz`](preprint/navarro_tiep_b3_arxiv_src.tar.gz)

## Problem Statement

> Let $p$ be an odd prime and $G$ a finite quasi-simple group. Let $\chi \in \mathrm{Irr}(G)$ have degree prime to $p$, and write the conductor of $\mathbb{Q}(\chi)$ as $c(\chi) = p^a m$ with $p \nmid m$. Does there exist a $p$-element $g \in G$ such that $\mathbb{Q}(\chi(g)) \subseteq \mathbb{Q}_{p^a}$ and $p \nmid [\mathbb{Q}_{p^a} : \mathbb{Q}(\chi(g))]$?

- **Reference:** G. Navarro and P. H. Tiep, *The fields of values of characters of degree not divisible by $p$*, Forum Math. Pi **9** (2021), e2, Conjecture B3; formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/NavarroTiepCharacterFieldsConjecture.lean).

## Result & Honest Verification Scope

We present an **affirmative paper + computer-assisted proof** of Conjecture B3 for all odd primes $p$ and all finite quasi-simple groups $G$ (which, by Theorems B1 and B2 of Navarro–Tiep 2021, completes the characterization of character fields of $p'$-degree irreducible characters of all finite groups for odd $p$).

- **Proof Architecture ([`proof/solution.md`](proof/solution.md)):** Discharges all sporadic universal covers, alternating covers, exceptional Schur multipliers, and small-characteristic cases via GAP `CTblLib` (46 universal tables, 156 central kernels; 592/592 high-conductor witnesses across 322 tables, 511/1,257 negative controls failing outside the $p'$-degree hypothesis); bounds the odd $p$-conductor via the semisimple parameter under regular embeddings and inseparable isogenies; identifies the centralizer of its high-order $p$-part as a rational Levi subgroup; and extracts a $p$-element witness via Steinberg tensoring (Geck–Malle Corollary 3.4.11) and modulo-$p$ linear-constituent counting on a Sylow $p$-subgroup.
- **Lean 4.36.0 Verification (Auxiliary, Not End-to-End):** Three Lean 4.36.0 files in [`lean/`](lean/) (`Reduction.lean`, `LocalCounts.lean`, `TypeA.lean`) kernel-verify **34 auxiliary theorems** (cyclotomic Galois equivalence, local counting mod $p$, and Type-$A$ lemmas; zero `sorry`, standard axioms only). The full Conjecture B3 relies on CFSG and Deligne–Lusztig / Lusztig series theory and is **not** formalized unconditionally in Lean 4.
- **Two-Round Independent Blind Adversarial Refereeing:** Passed two independent blind adversarial audits ([`audit/REFEREE_REPORT_round1.md`](audit/REFEREE_REPORT_round1.md), [`audit/FINAL_REFEREE_REPORT.md`](audit/FINAL_REFEREE_REPORT.md)), catching and repairing citation scope (Geck–Malle Theorem 3.3.22, Propositions 2.5.20–21, Corollary 3.4.11), disconnected-center degree divisibility, inseparable isogenies, and the `Sz(8)` degree-14 Frobenius eigenvalue distinction; final verdict `VERIFIED_AFTER_FIXES` (`fatal_flaws: []`, `remaining_gaps: []`, `citation_audit_passed: true`, `code_audit_passed: true`, `lean_audit_passed: true`).
- **AI Assistance Disclosure:** The proof, computational verifiers, auxiliary Lean 4 files, and two rounds of independent blind adversarial refereeing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with every GAP table check, root-system check, and Lean 4 file deterministically re-verified.
