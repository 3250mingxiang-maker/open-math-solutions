You are continuing a multi-round deep mathematical attack (Round 4) on the open conjecture `Kourovka_19_12` in `E:\AI\open-math-hunter\attempts\Kourovka_19_12`.

### Previous Round Status
- Status: `PARTIAL_PROGRESS`
- Summary: The universal statement remains open, with no counterexample satisfying simplicity or fundamental barrier found. Round 3 gives paper arguments for every target in all sufficiently large alternating groups (no numerical threshold), all rank-two deviations from a ground-field scalar in PSL_n(q), unipotent lifts of rank r for n >= 16r - 7, and semisimple lifts similar to their inverses of moving rank 2k for n >= 15k - 5. Sixteen new Lean lemmas and seven local Python verifiers pass, without certifying the complete infinite-family proofs.
- Full previous writeup: `E:\AI\open-math-hunter\attempts\Kourovka_19_12\solution.md`
- Previous verification/scripts are already in `E:\AI\open-math-hunter\attempts\Kourovka_19_12`.
- Formal Conjectures Lean 4 repo: `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Round 4 Mission (DO NOT repeat Round 3!)
1. Read `solution.md` and `RESULT.json` carefully to understand the EXACT bottleneck or unresolved cases.
2. Choose a **genuinely stronger or orthogonal attack**:
   - If Round 3 got close to a **proof** (e.g. a small list of remaining cases, or a candidate paper proof that needs auditing/closing or Lean formalization), focus ruthlessly on **closing every remaining gap** and verifying with Lean 4 (`#print axioms`) or airtight case-by-case code!
   - If Round 3 only searched small/naive cases for a **counterexample**, change strategy completely (e.g., algebraic/structural families, **RTX 5060 GPU acceleration via PyTorch CUDA / `nvcc` (keep VRAM <= 1.5 GB)**, C/C++/Clang compiled search, Z3/PySAT encoding, randomized local search/SA, or modular obstructions) to push 10x-100x deeper. Keep CPU thread pools / `lake env lean -j` to at most 2–3 threads so 4 concurrent workers do not overload the host CPU.
   - If you discover a genuine **fundamental barrier** (e.g. the conjecture provably implies Goldbach / Collatz / Riemann / famous unsolved analytic-NT problem), document that exact reduction clearly and set `"hard_barrier": true` in `RESULT.json` so the orchestrator knows further rounds are futile.
3. Strict anti-hallucination rules STILL apply: NEVER weaken the original theorem, NEVER use `sorry`/`admit`/custom `axiom`, NEVER bluff.
4. Update `solution.md` and `RESULT.json` (include `"round": 4` and `"hard_barrier": true/false`).
