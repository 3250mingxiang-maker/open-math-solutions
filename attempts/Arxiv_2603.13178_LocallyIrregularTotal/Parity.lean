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

/-- In a binary total colouring the two counts sum to the ordinary degree plus one. -/
theorem binary_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (cv : V → Fin 2) (ce : Sym2 V → Fin 2) (v : V) :
    totalDegree G cv ce 0 v + totalDegree G cv ce 1 v = G.degree v + 1 := by
  let s := Finset.univ.filter fun w => G.Adj v w
  have hs : s.card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v, G.neighborFinset_eq_filter]
  have aux (x : Fin 2) : x = 1 ↔ x ≠ 0 := by omega
  have h := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun w => ce s(v,w) = 0)
  dsimp [s] at h
  simp only [Finset.filter_filter] at h
  unfold totalDegree
  simp only [aux, ne_eq]
  dsimp [s] at hs
  split_ifs <;> omega

/-- The two degree parity classes may be coloured separately. -/
theorem tlir_of_parity_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Fin 2)
    (hp : ∀ u v, G.Adj u v → G.degree u % 2 = G.degree v % 2 → p u ≠ p v) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  let ce : Sym2 V → Fin 2 := Sym2.lift ⟨fun u v => if p u = p v then 1 else 0, by
    intro u v
    simp [eq_comm]⟩
  let n := fun v => (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v,w) = 0).card
  let cv : V → Fin 2 := fun v => if n v % 2 = (p v).val then 1 else 0
  have hzero (v : V) : totalDegree G cv ce 0 v % 2 = (p v).val := by
    change (n v + if cv v = 0 then 1 else 0) % 2 = (p v).val
    dsimp [cv]
    split_ifs <;> omega
  refine ⟨cv, ce, ?_⟩
  intro u v adj
  have hu := hzero u
  have hv := hzero v
  have h := hp u v adj
  have hsu := binary_sum G cv ce u
  have hsv := binary_sum G cv ce v
  have hce : ce s(u,v) = if p u = p v then 1 else 0 := rfl
  rw [hce]
  split <;> omega

omit [Fintype V] in
/-- The strict threshold is chosen at the last integer for which enough
    earlier neighbours are strictly below it. -/
theorem local_threshold (s : Finset V) (f : V → ℕ) (a : ℕ) :
    ∃ x : ℕ, x = a + 2 * (s.filter fun u => f u < x).card ∧
      ∀ u ∈ s, f u ≠ x := by
  let L := fun t : ℕ => s.filter fun u => f u < a + 2 * t
  let good := (Finset.range (s.card + 1)).filter fun t => t ≤ (L t).card
  have h0 : 0 ∈ good := by simp [good]
  let t := good.max' ⟨0, h0⟩
  have ht : t ∈ good := Finset.max'_mem _ _
  have hl : t ≤ (L t).card := (Finset.mem_filter.mp ht).2
  have hu : (L (t+1)).card ≤ t := by
    by_contra! h
    have hsize : (L (t+1)).card ≤ s.card := Finset.card_filter_le _ _
    have hmem : t + 1 ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    have hbad : t + 1 ≤ t := Finset.le_max' _ _ hmem
    omega
  have hsub : L t ⊆ L (t+1) := by
    intro u h
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hs, by omega⟩
  have heq : L t = L (t+1) :=
    Finset.eq_of_subset_of_card_le hsub (hu.trans hl)
  refine ⟨a + 2*t, ?_, ?_⟩
  · change a + 2*t = a + 2 * (L t).card
    rw [heq] at hl ⊢
    omega
  · intro u hs h
    have hm : u ∈ L (t+1) := Finset.mem_filter.mpr ⟨hs, by omega⟩
    rw [← heq] at hm
    have hlt : f u < a + 2*t := (Finset.mem_filter.mp hm).2
    omega

/-- The thresholds can be fixed one rank at a time. -/
theorem ordered_thresholds (s : V → Finset V) (ρ a : V → ℕ)
    (earlier : ∀ v, ∀ u ∈ s v, ρ u < ρ v) :
    ∃ r : V → ℕ, ∀ v, r v = a v + 2 * ((s v).filter fun u => r u < r v).card ∧
      ∀ u ∈ s v, r u ≠ r v := by
  classical
  have aux (n : ℕ) : ∃ r : V → ℕ, ∀ v, ρ v < n →
      r v = a v + 2 * ((s v).filter fun u => r u < r v).card ∧
      ∀ u ∈ s v, r u ≠ r v := by
    induction n with
    | zero => exact ⟨a, fun v h => by omega⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      choose x hx using fun v => local_threshold (s v) f (a v)
      let r := fun v => if ρ v = n then x v else f v
      refine ⟨r, fun v hv => ?_⟩
      have hprev (u : V) (hu : u ∈ s v) : r u = f u := by
        have := earlier v u hu
        exact ite_eq_right (by omega)
      have hfilter : ((s v).filter fun u => r u < r v) =
          ((s v).filter fun u => f u < r v) := by
        apply Finset.filter_congr
        intro u hu
        rw [hprev u hu]
      rw [hfilter]
      by_cases e : ρ v = n
      · have eq : r v = x v := ite_eq_left e
        rw [eq]
        exact ⟨(hx v).1, fun u hu => by rw [hprev u hu]; exact (hx v).2 u hu⟩
      · have eq : r v = f v := ite_eq_right e
        have hh := hf v (by omega)
        rw [eq]
        exact ⟨hh.1, fun u hu => by rw [hprev u hu]; exact hh.2 u hu⟩
  obtain ⟨r, hr⟩ := aux (Finset.univ.sup ρ + 1)
  exact ⟨r, fun v => hr v (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v)))⟩

/-- Conditional reduction. Colour 0 is red. On equal-parity edges inside one
    side of the cut, the later endpoint controls the colour. The premise
    `realize` is a degree-realization problem, with no irregularity required. -/
theorem tlir_of_realizable_targets (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ a : V → ℕ) (p : V → Fin 2)
    (inj : Function.Injective ρ)
    (ordered : ∀ u v, ρ u < ρ v → G.degree u ≤ G.degree v)
    (par : ∀ v, a v % 2 = (p v).val)
    (s : V → Finset V)
    (hs : ∀ u v, u ∈ s v ↔ G.Adj u v ∧ ρ u < ρ v ∧
      G.degree u % 2 = G.degree v % 2 ∧ p u = p v)
    (realize : ∀ f : V → ℕ, ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2),
      (∀ v, totalDegree G cv ce 0 v =
        a v + 2 * ((s v).filter fun u => f u < f v).card) ∧
      (∀ u v, u ∈ s v → (ce s(u,v) = 0 ↔ f u < f v)) ∧
      (∀ u v, G.Adj u v → G.degree u % 2 ≠ G.degree v % 2 →
        (ce s(u,v) = 0 ↔ p u ≠ p v))) :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  obtain ⟨r, hr⟩ := ordered_thresholds s ρ a (fun v u h => ((hs u v).mp h).2.1)
  obtain ⟨cv, ce, htotal, hsame, hother⟩ := realize r
  have hred (v : V) : totalDegree G cv ce 0 v = r v := (htotal v).trans (hr v).1.symm
  have hpar (v : V) : r v % 2 = (p v).val := by
    have := (hr v).1
    have := par v
    omega
  have forward (u v : V) (adj : G.Adj u v) (lt : ρ u < ρ v) :
      totalDegree G cv ce (ce s(u,v)) u ≠ totalDegree G cv ce (ce s(u,v)) v := by
    have hp := hpar u
    have hq := hpar v
    have du := binary_sum G cv ce u
    have dv := binary_sum G cv ce v
    rw [hred] at du dv
    have hdeg := ordered u v lt
    by_cases e : G.degree u % 2 = G.degree v % 2
    · by_cases h : p u = p v
      · have m := (hs u v).mpr ⟨adj, lt, e, h⟩
        have ne := (hr v).2 u m
        have hc := hsame u v m
        by_cases red : ce s(u,v) = 0
        · rw [red, hred, hred]
          exact ne
        · have blue : ce s(u,v) = 1 := by omega
          have : ¬r u < r v := mt hc.mpr red
          rw [blue]
          omega
      · by_cases red : ce s(u,v) = 0
        · rw [red, hred, hred]
          omega
        · have blue : ce s(u,v) = 1 := by omega
          rw [blue]
          omega
    · have hc := hother u v adj e
      by_cases red : ce s(u,v) = 0
      · have := hc.mp red
        rw [red, hred, hred]
        omega
      · have : p u = p v := by_contra fun h => red (hc.mpr h)
        have blue : ce s(u,v) = 1 := by omega
        rw [blue]
        omega
  refine ⟨cv, ce, fun u v adj => ?_⟩
  rcases lt_or_gt_of_ne (inj.ne adj.ne) with lt | gt
  · exact forward u v adj lt
  · rw [Sym2.eq_swap]
    exact (forward v u adj.symm gt).symm

#print axioms binary_sum
#print axioms tlir_of_parity_partition
#print axioms ordered_thresholds
#print axioms tlir_of_realizable_targets
end Arxiv.«2603.13178»
