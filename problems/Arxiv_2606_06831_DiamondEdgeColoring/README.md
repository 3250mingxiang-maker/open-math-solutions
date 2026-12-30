# Proper Edge Colorings with Rainbow Diamonds (`arXiv:2606.06831`, Conjecture 1.4) — Proved in Lean 4.36.0

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25794390.svg)](https://doi.org/10.5281/zenodo.25794390) ([Record `25794390`](https://zenodo.org/records/25794390); Concept DOI `10.5281/zenodo.25794389`)
- **PDF Preprint & arXiv Source:** [`preprint/diamond_edge_coloring_preprint.pdf`](preprint/diamond_edge_coloring_preprint.pdf) | [`preprint/diamond_edge_coloring_arxiv_src.tar.gz`](preprint/diamond_edge_coloring_arxiv_src.tar.gz)

## Problem Statement

> A *D-coloring* of a graph $G$ is a proper edge coloring in which every diamond subgraph ($K_4$ minus an edge) is rainbow, and the *D-chromatic index* $\chi'_D(G)$ is the minimum number of colors required. **Conjecture 1.4** (Runze Wang, `arXiv:2606.06831`) asserts that for every finite simple graph $G$ of maximum degree $\Delta$,
> $$\chi'_D(G) \le \binom{\Delta+1}{2} = \frac{1}{2}\Delta^2 + \frac{1}{2}\Delta.$$

- **References:** R. Wang, *Proper edge coloring with rainbow diamonds* ([arXiv:2606.06831](https://arxiv.org/abs/2606.06831), proved $\Delta \le 5$ and $\chi'_D(G) \le \frac{9}{16}\Delta^2 + \frac{1}{2}\Delta$); L. Tian and R. Wang, *A stronger upper bound on the D-chromatic index* ([arXiv:2609.01875](https://arxiv.org/abs/2609.01875), proved $(1-c)\frac{9}{16}\Delta^2$ for sufficiently large $\Delta$); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2606.06831/DiamondEdgeColoring.lean).

## Result: **Proved Unconditionally (with List-Coloring Strengthening & Sharpness)**

We prove Conjecture 1.4 unconditionally for **every finite simple graph $G$** with **zero additive error**, and establish the stronger arbitrary-list coloring theorem and sharpness on complete graphs:
$$\chi'_D(G) \le \chi'_{D,\ell}(G) \le \binom{\Delta+1}{2}, \qquad \chi'_D(K_{\Delta+1}) = \binom{\Delta+1}{2}.$$

## Verification (100% Unconditional End-to-End Lean 4.36.0 Kernel Proof)

- **Main Theorem ([`lean/solution.lean`](lean/solution.lean), 5,009 lines):** Proves the exact verbatim statement `Arxiv.«2606.06831».d_chromatic_index_le` from `FormalConjectures/Arxiv/2606.06831/DiamondEdgeColoring.lean` (SHA-256 `51fa6610ad9c71a23da52d058fc9a1eda324353a75f6d3f1c27696e749001dd7`), compiled independently with `lake env lean -j2 -DwarningAsError=true` (zero `sorry`, zero warnings, zero `native_decide`/custom axioms; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).
- **List-Coloring Strengthening & Sharpness ([`lean/list_coloring.lean`](lean/list_coloring.lean), 684 lines):** Proves `Arxiv.«2606.06831».d_list_coloring` (every edge given an arbitrary finite list of at least $\binom{\Delta+1}{2}$ colors) and `Arxiv.«2606.06831».d_chromatic_index_complete` ($\chi'_D(K_n) = \binom{n}{2}$), compiled with `-DwarningAsError=true` using only `[propext, Classical.choice, Quot.sound]`.
- **Independent Multi-Checker & Exact-Arithmetic Verification:** Replayed from an empty environment via `leanchecker`, `leanchecker-paranoid`, and Rust type-checker `NanoDa 0.4.17` (20,759 declarations, zero errors); independent Python rational arithmetic scripts ([`verify/verify_uniform.py`](verify/verify_uniform.py), [`verify/quadratic_certificates.py`](verify/quadratic_certificates.py)) verify all 136 path-gap coefficients, all 78 cut-gap coefficients, and the 120-rectangle rational covering.
- **AI Assistance Disclosure:** The proof, rational certificates, and end-to-end Lean 4.36.0 formalization were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration and independently machine-verified from scratch.
