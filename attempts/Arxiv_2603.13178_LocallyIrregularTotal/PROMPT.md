You are an elite research mathematician and Lean 4 + computational solver specialist.
Your mission is to attack a **strictly open** mathematical conjecture from Google DeepMind's `formal-conjectures` repository:

- Problem ID: `Arxiv_2603.13178_LocallyIrregularTotal`
- Source Lean file: `FormalConjectures/Arxiv/2603.13178/LocallyIrregularTotal.lean`

- Working directory (your dedicated isolated workspace): `E:\AI\open-math-hunter\attempts\Arxiv_2603.13178_LocallyIrregularTotal`
- Formal Conjectures Lean 4 repo (read-only reference / Lean checking): `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Workspace Discipline & Hardware Resource Policy (GPU + CPU)
- Keep ALL scripts, scratch files, experiments, and output artifacts strictly inside `E:\AI\open-math-hunter\attempts\Arxiv_2603.13178_LocallyIrregularTotal`.
- You have full unrestricted command execution so you can run Python, CUDA/PyTorch, Z3, PySAT, C/C++, or Lean 4 freely without prompts. Do NOT modify files outside `E:\AI\open-math-hunter\attempts\Arxiv_2603.13178_LocallyIrregularTotal` (if you copy a test file into `E:\AI\open-math-hunter\datasets\formal-conjectures` to run `lake env lean`, use a unique filename `_Test_Arxiv_2603.13178_LocallyIrregularTotal.lean` and delete it afterwards).
- **GPU Acceleration Available**: This machine has an **NVIDIA GeForce RTX 5060 Laptop GPU (8 GB VRAM)** with **CUDA 12.9 (`nvcc`)**, **PyTorch CUDA (`torch`, `cuda=True`)**, and **Numba** installed! For heavy parallel computations (large modular sieves, batch matrix/linear-algebra sweeps, randomized/simulated-annealing searches, character/trace/word batch checks), **prefer offloading to GPU** via PyTorch CUDA or compiled `.cu` CUDA kernels, keeping peak VRAM usage **<= 1.2 GB per worker** (since 5 workers share the 8 GB GPU).
- **CPU Load Limit**: Five concurrent math hunters share a 16-thread laptop CPU. Keep CPU multiprocessing, C++/Python thread pools, GAP workers, and `lake env lean -j` strictly to **at most 2 CPU threads** (`-j2`) so you do not saturate the host CPU.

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
# Locally irregular total colorings

Colour both the vertices and the edges of a graph $G$ with $k$ colours. A colour class $i$ gives a
total subgraph: its edges, its full vertices (the vertices of colour $i$) and its empty vertices
(the ends of its edges that have another colour). The *total degree* of a vertex in a class is the
number of edges of that colour at the vertex, plus $1$ if the vertex itself has that colour. The
colouring is locally irregular if in every class the two ends of every edge have different total
degrees. Let $\mathrm{tlir}(G)$ be the least number of colours that suffice. Baudon, Bensmail,
Przybyło and Woźniak conjectured in 2015 that $\mathrm{tlir}(G) \le 2$ for every graph. The paper
proves this for cacti, subcubic graphs and split graphs.

*Reference:* [arxiv/2603.13178](https://arxiv.org/abs/2603.13178)
**Locally Irregular Total Colorings of Graphs**
by *Anna Flaszczyńska, Aleksandra Gorzkowska, Igor Grzelec, Alfréd Onderko and Mariusz Woźniak*
-/

@[expose] public section

namespace Arxiv.«2603.13178»

variable {V : Type*} [Fintype V]

/-- The total degree of `v` in colour class `i`: the number of edges at `v` that have colour `i`,
plus $1$ if `v` has colour `i`. Here `cv` colours the vertices and `ce` colours the edges. The
values of `ce` on non-edges are ignored. -/
def totalDegree (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (cv : V → Fin k)
    (ce : Sym2 V → Fin k) (i : Fin k) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = i).card + if cv v = i then 1 else 0

/-- A total colouring with `k` colours is locally irregular if every edge has ends with different
total degrees in the colour class of the edge. -/
def IsLocallyIrregularTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (cv : V → Fin k) (ce : Sym2 V → Fin k) : Prop :=
  ∀ u v, G.Adj u v →
    totalDegree G cv ce (ce s(u, v)) u ≠ totalDegree G cv ce (ce s(u, v)) v

/-- **Total Local Irregularity Conjecture**: every finite graph has a locally irregular total
colouring with $2$ colours. -/
@[category research open, AMS 5]
theorem tlir_le_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  sorry

end Arxiv.«2603.13178»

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

### Required Output Files in `E:\AI\open-math-hunter\attempts\Arxiv_2603.13178_LocallyIrregularTotal`
1. `solution.md` — Clear mathematical writeup of what you tried, computational findings, and (if solved/disproved) the full proof or counterexample witness.
2. `RESULT.json` — Strictly valid JSON with keys:
   ```json
   {
     "problem_id": "Arxiv_2603.13178_LocallyIrregularTotal",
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
