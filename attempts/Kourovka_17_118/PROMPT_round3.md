You are continuing a multi-round deep mathematical attack (Round 3) on the open conjecture `Kourovka_17_118` in `E:\AI\open-math-hunter\attempts\Kourovka_17_118`.

### Previous Round Status
- Status: `PARTIAL_PROGRESS`
- Summary: A paper argument and a locally generated, independently replayed 256147-pivot Lie calculation give the sharp unrestricted value B_5 = 5^9, L_5 = 25 and Delta_5 = 4/125 without using an external Burnside presentation computation. I proved a criterion for minimum-class realizations via new K_m identities and a single associative vector, and necessary conditions on extra Lie relations in the higher-class case. At 7 the restricted exclusions reach 2018016 coefficients, but B_7 >= 7^13 is still only a lower bound and the assertion for all primes remains open.
- Full previous writeup: `E:\AI\open-math-hunter\attempts\Kourovka_17_118\solution.md`
- Previous verification/scripts are already in `E:\AI\open-math-hunter\attempts\Kourovka_17_118`.
- Formal Conjectures Lean 4 repo: `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Round 3 Mission (DO NOT repeat Round 2!)
1. Read `solution.md` and `RESULT.json` carefully to understand the EXACT bottleneck or unresolved cases.
2. Choose a **genuinely stronger or orthogonal attack**:
   - If Round 2 got close to a **proof** (e.g. a small list of remaining cases, or a candidate paper proof that needs auditing/closing or Lean formalization), focus ruthlessly on **closing every remaining gap** and verifying with Lean 4 (`#print axioms`) or airtight case-by-case code!
   - If Round 2 only searched small/naive cases for a **counterexample**, change strategy completely (e.g., algebraic/structural families, **RTX 5060 GPU acceleration via PyTorch CUDA / `nvcc` (keep VRAM <= 1.5 GB)**, C/C++/Clang compiled search, Z3/PySAT encoding, randomized local search/SA, or modular obstructions) to push 10x-100x deeper. Keep CPU thread pools / `lake env lean -j` to at most 2–3 threads so 4 concurrent workers do not overload the host CPU.
   - If you discover a genuine **fundamental barrier** (e.g. the conjecture provably implies Goldbach / Collatz / Riemann / famous unsolved analytic-NT problem), document that exact reduction clearly and set `"hard_barrier": true` in `RESULT.json` so the orchestrator knows further rounds are futile.
3. Strict anti-hallucination rules STILL apply: NEVER weaken the original theorem, NEVER use `sorry`/`admit`/custom `axiom`, NEVER bluff.
4. Update `solution.md` and `RESULT.json` (include `"round": 3` and `"hard_barrier": true/false`).
