You are continuing a multi-round deep mathematical attack (Round 7) on the open conjecture `Kourovka_20_12` in `E:\AI\open-math-hunter\attempts\Kourovka_20_12`.

### Previous Round Status
- Status: `PARTIAL_PROGRESS`
- Summary: The unrestricted converse U2 implies Un remains open. No counterexample was found. All 13 remaining (4,4,4) matching/triangle markings are excluded. At total twelve only 11 matching/matching markings remain, indices 0–5 and 11–15. In any such failure the normalized input generates a nonamenable group on at most three generators with abelianization of order at most 120 and prime divisors at most 17. The normalized middle set generates the entire input for 10 matching markings (0–5, 11–12, 14–15), with pairwise difference bounds 4 and 7 up to reversal. The lower bound on the total size of a bad triple remains twelve.
- Full previous writeup: `E:\AI\open-math-hunter\attempts\Kourovka_20_12\solution.md`
- Previous verification/scripts are already in `E:\AI\open-math-hunter\attempts\Kourovka_20_12`.
- Formal Conjectures Lean 4 repo: `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Round 7 Mission (DO NOT repeat Round 6!)
1. Read `solution.md` and `RESULT.json` carefully to understand the EXACT bottleneck or unresolved cases.
2. Choose a **genuinely stronger or orthogonal attack**:
   - If Round 6 got close to a **proof** (e.g. a small list of remaining cases, or a candidate paper proof that needs auditing/closing or Lean formalization), focus ruthlessly on **closing every remaining gap** and verifying with Lean 4 (`#print axioms`) or airtight case-by-case code!
   - If Round 6 only searched small/naive cases for a **counterexample**, change strategy completely (e.g., algebraic/structural families, **RTX 5060 GPU acceleration via PyTorch CUDA / `nvcc` (keep VRAM <= 1.5 GB)**, C/C++/Clang compiled search, Z3/PySAT encoding, randomized local search/SA, or modular obstructions) to push 10x-100x deeper. Keep CPU thread pools / `lake env lean -j` to at most 2–3 threads so 4 concurrent workers do not overload the host CPU.
   - If you discover a genuine **fundamental barrier** (e.g. the conjecture provably implies Goldbach / Collatz / Riemann / famous unsolved analytic-NT problem), document that exact reduction clearly and set `"hard_barrier": true` in `RESULT.json` so the orchestrator knows further rounds are futile.
3. Strict anti-hallucination rules STILL apply: NEVER weaken the original theorem, NEVER use `sorry`/`admit`/custom `axiom`, NEVER bluff.
4. Update `solution.md` and `RESULT.json` (include `"round": 7` and `"hard_barrier": true/false`).
