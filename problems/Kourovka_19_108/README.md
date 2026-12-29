# Kourovka Notebook Problem 19.108 (T. Wilde) — Disproved (Unconditional Lean 4.36.0 Proof)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25759658.svg)](https://doi.org/10.5281/zenodo.25759658) ([Record `25759658`](https://zenodo.org/records/25759658); Concept DOI `10.5281/zenodo.25759657`)
- **PDF Preprint & arXiv Source:** [`preprint/kourovka_19_108_preprint.pdf`](preprint/kourovka_19_108_preprint.pdf) | [`preprint/kourovka_19_108_arxiv_src.tar.gz`](preprint/kourovka_19_108_arxiv_src.tar.gz)

## Problem Statement

> Let $P$ be a finite $p$-group, where $p$ is an odd prime. Let $\chi$ be a complex irreducible character of $P$. If $\chi(x) \neq 0$ for some $x \in P$, is it true that the order of $x$ must divide $|P|/\chi(1)^2$?

- **Reference:** *The Kourovka Notebook* ([arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52), Problem 19.108, T. Wilde); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/19_108.lean).

## Result: **No (Disproved)**

We construct an explicit finite $3$-group $P$ of order **$3^{112}$** having an irreducible complex character $\chi \in \mathrm{Irr}(P)$ of degree **$\chi(1) = 3^{55}$** and an element $x \in P$ of order **$27$** with
$$\chi(x) = 3^{37} = 450{,}283{,}905{,}890{,}997{,}363 \neq 0,$$
even though $|P|/\chi(1)^2 = 3^{112} / (3^{55})^2 = 9$ and $27 \nmid 9$.

## Verification (100% Unconditional End-to-End Lean 4.36.0 Kernel Proof)

- **Lean 4.36.0 Formal Disproof ([`lean/solution.lean`](lean/solution.lean)):** A single self-contained 646-line file proving the **exact literal negation** `Kourovka.«19.108».not_kourovka_19_108` of `FormalConjectures/Kourovka/19_108.lean`, compiled cleanly with `lake env lean -j2 -DwarningAsError=true` (zero `sorry`, zero warnings, only standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Independent Exact-Arithmetic Python Certificate ([`verify/verify_counterexample.py`](verify/verify_counterexample.py)):** Zero external dependencies; independently checks the ring/group laws, cocycle, free orbit, character norm $= 1$, $o(x) = 27$, and exact cyclotomic reduction $\chi(x) = 3^{37}$.
- **AI Assistance Disclosure:** The counterexample construction, Lean 4 formalization, and verification scripts were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration and independently machine-verified end-to-end in the Lean 4.36.0 kernel.
