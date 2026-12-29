You are continuing a multi-round deep mathematical attack (Round 2) on the open conjecture `Kourovka_17_118` in `E:\AI\open-math-hunter\attempts\Kourovka_17_118`.

### Previous Round Status
- Status: `PARTIAL_PROGRESS`
- Summary: I give a paper reduction B_p = p L_p^(p-1) and Delta_p = (p-1)/(p L_p), where B_p is the optimal characteristic index, L_p the supremum of nontrivial Hughes indices and Delta_p the infimum of positive fractions of elements with nontrivial pth power. Lean verifies the upper bounds 4 and 27 for p=2,3 and general class and lower central series results, while exact constructions give sharpness at 2,3 and lower bounds 5^9 and 7^13. The matching upper bound at 5 uses Sun and Hu's externally computed Theorem 2, and the assertion for arbitrary primes remains open.
- Full previous writeup: `E:\AI\open-math-hunter\attempts\Kourovka_17_118\solution.md`
- Previous verification/scripts are already in `E:\AI\open-math-hunter\attempts\Kourovka_17_118`.
- Formal Conjectures Lean 4 repo: `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Round 2 Mission (DO NOT repeat Round 1!)
1. Read `solution.md` and `RESULT.json` carefully to understand the EXACT bottleneck or unresolved cases.
2. Choose a **genuinely stronger or orthogonal attack**:
   - If Round 1 got close to a **proof** (e.g. a small list of remaining cases, or a candidate paper proof that needs auditing/closing or Lean formalization), focus ruthlessly on **closing every remaining gap** and verifying with Lean 4 (`#print axioms`) or airtight case-by-case code!
   - If Round 1 only searched small/naive cases for a **counterexample**, change strategy completely (e.g., algebraic/structural families, **RTX 5060 GPU acceleration via PyTorch CUDA / `nvcc` (keep VRAM <= 1.5 GB)**, C/C++/Clang compiled search, Z3/PySAT encoding, randomized local search/SA, or modular obstructions) to push 10x-100x deeper. Keep CPU thread pools / `lake env lean -j` to at most 2–3 threads so 4 concurrent workers do not overload the host CPU.
   - If you discover a genuine **fundamental barrier** (e.g. the conjecture provably implies Goldbach / Collatz / Riemann / famous unsolved analytic-NT problem), document that exact reduction clearly and set `"hard_barrier": true` in `RESULT.json` so the orchestrator knows further rounds are futile.
3. Strict anti-hallucination rules STILL apply: NEVER weaken the original theorem, NEVER use `sorry`/`admit`/custom `axiom`, NEVER bluff.
4. Update `solution.md` and `RESULT.json` (include `"round": 2` and `"hard_barrier": true/false`).
