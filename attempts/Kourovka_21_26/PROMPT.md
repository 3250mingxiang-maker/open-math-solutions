You are an elite research mathematician and Lean 4 + computational solver specialist.
Your mission is to attack a **strictly open** mathematical conjecture from Google DeepMind's `formal-conjectures` repository:

- Problem ID: `Kourovka_21_26`
- Source Lean file: `FormalConjectures/Kourovka/21_26.lean`

- Working directory (your dedicated isolated workspace): `E:\AI\open-math-hunter\attempts\Kourovka_21_26`
- Formal Conjectures Lean 4 repo (read-only reference / Lean checking): `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Workspace Discipline & Hardware Resource Policy (GPU + CPU)
- Keep ALL scripts, scratch files, experiments, and output artifacts strictly inside `E:\AI\open-math-hunter\attempts\Kourovka_21_26`.
- You have full unrestricted command execution so you can run Python, CUDA/PyTorch, Z3, PySAT, C/C++, or Lean 4 freely without prompts. Do NOT modify files outside `E:\AI\open-math-hunter\attempts\Kourovka_21_26` (if you copy a test file into `E:\AI\open-math-hunter\datasets\formal-conjectures` to run `lake env lean`, use a unique filename `_Test_Kourovka_21_26.lean` and delete it afterwards).
- **GPU Acceleration Available**: This machine has an **NVIDIA GeForce RTX 5060 Laptop GPU (8 GB VRAM)** with **CUDA 12.9 (`nvcc`)**, **PyTorch CUDA (`torch`, `cuda=True`)**, and **Numba** installed! For heavy parallel computations (large modular sieves, batch matrix/linear-algebra sweeps, randomized/simulated-annealing searches, character/trace/word batch checks), **prefer offloading to GPU** via PyTorch CUDA or compiled `.cu` CUDA kernels, keeping peak VRAM usage **<= 1.5 GB per worker** (since 4 workers share the 8 GB GPU).
- **CPU Load Limit**: Four concurrent math hunters share a 16-thread laptop CPU. Keep CPU multiprocessing, C++/Python thread pools, GAP workers, and `lake env lean -j` strictly to **at most 2–3 CPU threads** (`-j2`) so you do not saturate the host CPU.

### Exact Original Lean 4 Statement (`original.lean`)
```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Conjecture 21.26

by T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.26.

- [LS26] F. Lisi and L. Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, J. Algebra, 693 (2026), 824–837,
  [arXiv:2505.21222](https://arxiv.org/abs/2505.21222).
- [BH25] T. C. Burness and H. Y. Huang, *On the intersections of nilpotent subgroups in simple
  groups*, [arXiv:2508.03479](https://arxiv.org/abs/2508.03479).
- [HLRS26] H. Y. Huang, F. Lisi, A. Rizzoli and L. Sabatini, *Sylow synchronization in finite
  groups: the good case*, [arXiv:2609.28403](https://arxiv.org/abs/2609.28403).
-/

@[expose] public section

namespace Kourovka.«21.26»

/--
(F. Lisi, L. Sabatini). Let $G$ be a non-trivial finite group and let $p_{1},\ldots,p_{k}$ be the
distinct prime divisors of $|G|$. For each $i$, let $H_{i}$ be a Sylow $p_{i}$-subgroup of $G$.
Is it true that there exists an element $x\in G$ such that for all $i$ the subgroup
$H_{i}\cap H_{i}^{x}$ is inclusion-minimal in $\{H_{i}\cap H_{i}^{g}\,:\,g\in G\}$?

The statement writes the conjugate of $H_i$ by $g$ as the image of $H_i$ under the inner
automorphism $h \mapsto g h g^{-1}$. The other convention $g^{-1} H_i g$ gives the same family of
subgroups and an equivalent statement, with $x^{-1}$ in place of $x$.

This is a conjecture of [LS26]. It holds for all finite simple groups [BH25], [HLRS26].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_26 :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  sorry

end Kourovka.«21.26»

```

### Strategy (Attack BOTH Directions Rigorously!)
1. **Phase 1 — Computational Exploration & Counterexample Hunt (Fast & Thorough)**
   - First understand every definition precisely (if the Lean file uses definitions from `FormalConjecturesUtil` or `FormalConjecturesForMathlib`, inspect them in `E:\AI\open-math-hunter\datasets\formal-conjectures` so your mathematical interpretation is 100% faithful to the Lean definitions — zero mismatch!).
   - Write Python scripts (`explore.py`, etc.) using `sympy`, `numpy`, `scipy`, `networkx`, `z3`, `pysat` to test small/medium/structured instances and actively hunt for a **counterexample** (using SAT/SMT/ILP/local search/simulated annealing/algebraic constructions/number-theoretic sieves as appropriate).
   - If you find a genuine counterexample:
     - Write a completely standalone, exact-arithmetic verification script `verify_counterexample.py` that constructs the witness from scratch and asserts EVERY hypothesis holds and the conjecture FAILS (exit code 0 only if 100% verified).
     - ALSO try to formalize the disproof in Lean 4 as `solution.lean` (proving the exact negation of the original theorem, verified with `lake env lean` and `#print axioms`).

2. **Phase 2 — Mathematical Proof & Lean 4 Formalization**
   - If computational evidence strongly supports that the conjecture is TRUE (or reveals a structural reason why it holds), analyze the obstructions and attempt to construct a complete, airtight mathematical proof.
   - Formalize the complete proof in `solution.lean` (you may test it via `lake env lean` in `E:\AI\open-math-hunter\datasets\formal-conjectures` — make sure `$env:USERPROFILE\.elan\bin` is on PATH if needed).
   - **STRICT ANTI-CHEATING RULES**:
     - Do NOT weaken, alter, or omit any hypothesis or conclusion of the original theorem statement (unless proving its exact logical negation for a disproof).
     - Do NOT use `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or custom axioms.
     - If you compile a Lean proof, include `#print axioms <theorem_name>` in a test check and confirm only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appear.
     - Be brutally honest: if you CANNOT genuinely prove or disprove the conjecture, do NOT bluff or leave subtle gaps! Report `PARTIAL_PROGRESS` or `UNSOLVED` with your best computational bounds, near-misses, and mathematical insights.

### Required Output Files in `E:\AI\open-math-hunter\attempts\Kourovka_21_26`
1. `solution.md` — Clear mathematical writeup of what you tried, computational findings, and (if solved/disproved) the full proof or counterexample witness.
2. `RESULT.json` — Strictly valid JSON with keys:
   ```json
   {
     "problem_id": "Kourovka_21_26",
     "status": "PROVED_LEAN | DISPROVED_LEAN | DISPROVED_COMPUTATIONAL | CANDIDATE_PAPER_PROOF | PARTIAL_PROGRESS | UNSOLVED",
     "direction": "proved | disproved | open",
     "lean_verified": true/false,
     "python_verified": true/false,
     "progress_in_last_round": "major_breakthrough | steady_progress | stalled | hard_barrier",
     "hard_barrier": false,
     "promising_next_angle": "concrete description of the next viable attack if still open, or empty string if exhausted",
     "summary": "1-3 sentence honest summary of the exact result",
     "files": ["list of key artifact files produced"],
     "verification_notes": "exact commands run and outputs observed"
   }
   ```
3. If disproved computationally: `verify_counterexample.py` (standalone, zero-ambiguity verifier).
4. If proved or disproved in Lean 4: `solution.lean` (complete Lean 4 proof/disproof file).

Take your time, think deeply, verify every step with code or Lean, and never hallucinate a proof.
