You are an elite research mathematician and Lean 4 + computational solver specialist.
Your mission is to attack a **strictly open** mathematical conjecture from Google DeepMind's `formal-conjectures` repository:

- Problem ID: `Arxiv_2606.06831_DiamondEdgeColoring`
- Source Lean file: `FormalConjectures/Arxiv/2606.06831/DiamondEdgeColoring.lean`

- Working directory (your dedicated isolated workspace): `E:\AI\open-math-hunter\attempts\Arxiv_2606.06831_DiamondEdgeColoring`
- Formal Conjectures Lean 4 repo (read-only reference / Lean checking): `E:\AI\open-math-hunter\datasets\formal-conjectures`

### Workspace Discipline & Hardware Resource Policy (GPU + CPU)
- Keep ALL scripts, scratch files, experiments, and output artifacts strictly inside `E:\AI\open-math-hunter\attempts\Arxiv_2606.06831_DiamondEdgeColoring`.
- You have full unrestricted command execution so you can run Python, CUDA/PyTorch, Z3, PySAT, C/C++, or Lean 4 freely without prompts. Do NOT modify files outside `E:\AI\open-math-hunter\attempts\Arxiv_2606.06831_DiamondEdgeColoring` (if you copy a test file into `E:\AI\open-math-hunter\datasets\formal-conjectures` to run `lake env lean`, use a unique filename `_Test_Arxiv_2606.06831_DiamondEdgeColoring.lean` and delete it afterwards).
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
# Proper edge colorings with rainbow diamonds

A *diamond* is the graph $K_4$ minus an edge. A *D-coloring* of a graph $G$ is a proper edge
coloring such that every diamond subgraph of $G$ is rainbow, meaning that its five edges get
distinct colors. The *D-chromatic index* $\chi'_D(G)$ is the least number of colors in a D-coloring
of $G$. This is a weakening of the B-coloring of Gyárfás and Sárközy.

In analogy with the Erdős–Nešetřil conjecture on the strong chromatic index, the paper conjectures
that $\chi'_D(G) \le \Delta^2 / 2 + \Delta / 2$ for every graph of maximum degree $\Delta$. The
bound would be sharp, since $K_{\Delta+1}$ needs $\binom{\Delta + 1}{2}$ colors. The paper verifies
the conjecture for $\Delta \le 5$ and proves the general upper bound $9 \Delta^2 / 16 + \Delta / 2$.

*Reference:* [arxiv/2606.06831](https://arxiv.org/abs/2606.06831)
**Proper edge coloring with rainbow diamonds**
-/

@[expose] public section

namespace Arxiv.«2606.06831»

open SimpleGraph

variable {V : Type*}

/-- An edge coloring `c` of `G` is a D-coloring if it is proper and every diamond subgraph is
rainbow. The coloring is a function on the edges of `G`, that is on the subtype `G.edgeSet`, so
that a graph with no edges has the empty coloring and uses no colors.

A diamond has a vertex pair $a, b$ joined to two vertices $x, y$, with $a \sim b$, and `x`, `y` both
adjacent to `a` and `b`. Its only pairs of disjoint edges are $ax, by$ and $ay, bx$; all other pairs
of edges meet and are separated by properness. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ u v w (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w →
    c ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ≠ c ⟨s(u, w), G.mem_edgeSet.mpr huw⟩) ∧
  ∀ a b x y (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y),
    G.Adj a b → x ≠ y →
    c ⟨s(a, x), G.mem_edgeSet.mpr hax⟩ ≠ c ⟨s(b, y), G.mem_edgeSet.mpr hby⟩ ∧
    c ⟨s(a, y), G.mem_edgeSet.mpr hay⟩ ≠ c ⟨s(b, x), G.mem_edgeSet.mpr hbx⟩

/-- The D-chromatic index of `G`: the least number of colors in a D-coloring. -/
noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}

/--
**Conjecture 1.4** of the paper: every finite graph of maximum degree $\Delta$ has D-chromatic index
at most $\Delta^2 / 2 + \Delta / 2 = \binom{\Delta + 1}{2}$.
-/
@[category research open, AMS 5]
theorem d_chromatic_index_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dChromaticIndex G ≤ (G.maxDegree + 1).choose 2 := by
  sorry

end Arxiv.«2606.06831»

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

### Required Output Files in `E:\AI\open-math-hunter\attempts\Arxiv_2606.06831_DiamondEdgeColoring`
1. `solution.md` — Clear mathematical writeup of what you tried, computational findings, and (if solved/disproved) the full proof or counterexample witness.
2. `RESULT.json` — Strictly valid JSON with keys:
   ```json
   {
     "problem_id": "Arxiv_2606.06831_DiamondEdgeColoring",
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
