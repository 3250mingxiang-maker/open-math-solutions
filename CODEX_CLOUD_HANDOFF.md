# Codex Cloud Handoff — Kourovka_19_12

- **Problem:** Kourovka Problem 19.12 (Bezerra–Halasi–Maróti–Sidki: Conjugacy-Expansive Finite Simple Groups)
- **Branch:** `wip/kourovka-19-12-round4-handoff`
- **Target Directory:** `attempts/Kourovka_19_12/`
- **Original Formal Statement:** `attempts/Kourovka_19_12/original.lean`
- **Local Status:** Completed 4 consecutive major_breakthrough rounds (Round 5 partially started locally).

## Latest Local RESULT.json
- **Status:** `PARTIAL_PROGRESS`
- **Progress:** `major_breakthrough`
- **Summary:** The universal statement remains open with no counterexample satisfying simplicity or fundamental barrier found. Round 4 gives paper arguments for every target of PSL_n(q) in all sufficiently large dimensions uniformly in q (no numerical threshold), every cyclic target for n >= 4, and every rank-r deviation from a ground-field scalar for r >= 3 and n >= 100r^2. Exact C++ verification covers every target of PSL_n(2) for 4 <= n <= 10, and twelve new Lean lemmas and four Python checks pass without certifying the infinite-family proofs.
- **Promising Next Angle:** For growing-rank unitary groups, prove the analogue of the strict characteristic-polynomial growth bound (6) for self-dual polynomials on nondegenerate blocks. For effective PSL coverage, handle target invariant-factor degrees (n-1,1) by adding a fixed line to the cyclic factorization and count the excluded partners. The unknown alternating and bounded-rank cutoffs still need effective proofs or certificates.

## Strict Ground Rules for Codex Cloud
1. **Do NOT touch `problems/` or `README.md` on this branch** — do all work inside `attempts/Kourovka_19_12/`.
2. **Exact statement fidelity:** Never weaken, reinterpret, or use tautological `answer` encodings against `attempts/Kourovka_19_12/original.lean`.
3. **Honest verification:** Any Lean 4 claim must compile with zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), and zero warnings; any numerical/combinatorial check must use exact integer/rational arithmetic or independently replayed witnesses.
4. **Before finishing your session**, commit a clean checkpoint on this branch (`attempts/Kourovka_19_12/RESULT.json`, `solution.md`, all code/Lean files, removing temporary build artifacts / large logs) and print a concise status summary.
