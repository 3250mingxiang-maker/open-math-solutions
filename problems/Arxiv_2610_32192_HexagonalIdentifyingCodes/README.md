# Minimum Density of an Identifying Code in the Infinite Hexagonal Grid (`53/126`)

- **Author:** Bohao Xue (Zhejiang University)
- **Zenodo Preprint DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25719056.svg)](https://doi.org/10.5281/zenodo.25719056) ([https://zenodo.org/records/25719056](https://zenodo.org/records/25719056))
- **PDF Preprint & arXiv Source:** [`preprint/arxiv_2610_32192_preprint.pdf`](preprint/arxiv_2610_32192_preprint.pdf) | [`preprint/arxiv_2610_32192_arxiv_src.tar.gz`](preprint/arxiv_2610_32192_arxiv_src.tar.gz)

## Problem Statement

> What is the infimum of the upper densities of identifying codes of the infinite hexagonal grid (known to lie between $5/12$ and $53/126$)?

- **Reference:** Rudini Sampaio, *Identifying codes of Archimedean grids* ([arXiv:2610.32192](https://arxiv.org/abs/2610.32192)); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean).

## Result & Verification Scope

We prove by a **computer-assisted exact integer discharging proof** that the exact minimum density is **$53/126$** (matching the attaining periodic construction of Salo and Törmä, with **zero rational gap**, holding both for upper/lower square box densities and graph-ball densities).

### Honest Scope & Boundaries
- **Full Theorem (Exact Integer Discharging + Exhaustive Local C++ Enumeration):** Proved in [`proof/solution.md`](proof/solution.md) (with optional rigidity analysis in [`proof/switch_rigidity.md`](proof/switch_rigidity.md)) and compiled into [`preprint/arxiv_2610_32192_preprint.pdf`](preprint/arxiv_2610_32192_preprint.pdf). All accept/reject tests use exact integer and rational arithmetic (`floor6 = 2889624`, zero floating-point inequalities).
- **Lean 4.36.0 Kernel Verification (Partial):** Four Lean 4.36.0 files in [`lean/`](lean/) (`UpperBound.lean`, `PeriodicReduction.lean`, `ChargeAccounting.lean`, `AuditBridge.lean`) kernel-verify the attaining $53/126$ periodic code, the periodic reduction, and the charge-accounting algebra with zero `sorry` and only standard axioms `[propext, Classical.choice, Quot.sound]`. The finite local enumerations and their geometric instantiation remain external to Lean.
- **Two-Round Independent Blind Adversarial Audit (`VERIFIED_PUBLISHABLE`):** Passed two full independent blind adversarial referee rounds (including four independent C++ implementations, zero-shared-code re-enumeration of all 5,777,479 legal 24-site words / 4,571,712 low orbits / 22,300,989 legal contacts, boundary-safety checks confirming zero outside-dependent rows, and negative mutation tests; Round 2 final verdict `VERIFIED_PUBLISHABLE`, `fatal_flaws: []`, `fixed_gaps: []`, `remaining_gaps: []`).
- **Third-Party Data Link (Not Redistributed):** To respect third-party redistribution terms, `Tsujimura.zip` is **not** redistributed in this repository. To replay from scratch, download Tsujimura's archived dataset directly from [https://doi.org/10.5281/zenodo.24136377](https://doi.org/10.5281/zenodo.24136377) (SHA-256 `8160a801b9216385f4e6b3c442fb70b33214f4bc23509b46710c8a1f0c016409`), gunzip `verify/round3_certificate.json.gz`, and follow the commands in `proof/solution.md`.
- **AI Assistance Disclosure:** The proof, exact C++/Python verifiers, Lean 4 formalizations, and two rounds of independent blind adversarial refereeing were developed with AI assistance (`gpt-6.3-astra`) under the author's orchestration, with all numerical certificates, zero-shared-code C++ replays, and Lean 4 declarations deterministically verified.
