/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Spectrum

/-!
# Summing bounds on balls of directions

Only lower bounds on cumulative counts are needed. No equality in a word
growth bound or in the actual sizes of consecutive layers is assumed.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Support
open scoped Pointwise

noncomputable def cumulative (c : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range (j+1), c i

theorem sum_by_parts (c w : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range (k+1), c j * w j) =
      (∑ j ∈ range k, cumulative c j * (w j - w (j+1))) + cumulative c k * w k := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
    have e : cumulative c (k+1) = cumulative c k + c (k+1) := sum_range_succ _ _
    rw [sum_range_succ _ (k+1), ih, sum_range_succ _ k, e]
    ring

variable {ι : Type*} [DecidableEq ι]

theorem point_layers (S : ℕ → Finset ι) (w : ℕ → ℝ) (k : ℕ)
    (mono : ∀ j, w (j+1) ≤ w j) {x : ι} {v : ℝ}
    (bound : ∀ j ≤ k, x ∈ S j → w j ≤ v) :
    (∑ j ∈ range k, if x ∈ S j then w j - w (j+1) else 0) ≤ max (v-w k) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih fun j hj => bound j (Nat.le.step hj)
    rw [sum_range_succ]
    by_cases hx : x ∈ S k
    · have hk := bound k (Nat.le_succ _) hx
      rw [ite_eq_left hx]
      rw [max_eq_left (sub_nonneg.mpr hk)] at h
      exact le_trans (by linarith : _ ≤ v-w (k+1)) (le_max_left _ _)
    · rw [ite_eq_right hx, add_zero]
      exact h.trans (max_le_max (sub_le_sub_left (mono k) _) le_rfl)

/-- If f attains at least w j on a set of at least c₀+...+cⱼ points
    for every j ≤ k, its sum dominates the sum of the weighted counts. -/
theorem count_layers [Fintype ι] (S : ℕ → Finset ι) (c w : ℕ → ℝ)
    (k : ℕ) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (hw : 0 ≤ w k)
    (mono : ∀ j, w (j+1) ≤ w j)
    (size : ∀ j ≤ k, cumulative c j ≤ (S j).card)
    (bound : ∀ j ≤ k, ∀ x ∈ S j, w j ≤ f x) :
    (∑ j ∈ range (k+1), c j * w j) ≤ ∑ x, f x := by
  have row (j : ℕ) (t : ℝ) : (∑ x, if x ∈ S j then t else 0) = (S j).card * t := by
    simp
  rw [sum_by_parts]
  calc
    _ ≤ (∑ j ∈ range k, (S j).card * (w j - w (j+1))) + (S k).card * w k := by
      refine add_le_add (sum_le_sum fun j hj => ?_) (mul_le_mul_of_nonneg_right (size k le_rfl) hw)
      exact mul_le_mul_of_nonneg_right (size j (mem_range.mp hj).le) (sub_nonneg.mpr (mono j))
    _ ≤ ∑ x, f x := by
      simp_rw [← row]
      rw [sum_comm, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have below (j : ℕ) (hj : j ≤ k) : x ∈ S j → w j ≤ f x := bound j hj x
      have h := point_layers S w k mono below
      by_cases hx : x ∈ S k
      · rw [ite_eq_left hx]
        rw [max_eq_left (sub_nonneg.mpr (below k le_rfl hx))] at h
        linarith
      · rw [ite_eq_right hx, add_zero]
        exact h.trans (max_le (sub_le_self _ hw) (hf x))

/-- Negative lower bounds at the largest radii are harmless when the
    nominal cumulative counts are nonnegative and nondecreasing. -/
theorem count_levels [Fintype ι] (S : ℕ → Finset ι) (A w : ℕ → ℝ)
    (k : ℕ) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hw : ∀ j, w (j+1) ≤ w j) (hA : 0 ≤ A 0) (inc : ∀ j, A j ≤ A (j+1))
    (size : ∀ j ≤ k, A j ≤ (S j).card)
    (bound : ∀ j ≤ k, ∀ x ∈ S j, w j ≤ f x) :
    (∑ j ∈ range k, A j * (w j-w (j+1))) + A k * w k ≤ ∑ x, f x := by
  let c : ℕ → ℝ := fun
    | 0 => A 0
    | j+1 => A (j+1) - A j
  have hc (j : ℕ) : 0 ≤ c j := by
    cases j with
    | zero => exact hA
    | succ j => exact sub_nonneg.mpr (inc j)
  have cum (j : ℕ) : cumulative c j = A j := by
    induction j with
    | zero => simp [cumulative,c]
    | succ j ih =>
      change (∑ i ∈ range (j+1+1), c i) = _
      rw [sum_range_succ, show ∑ i ∈ range (j+1), c i = A j from ih]
      change A j + (A (j+1) - A j) = _
      ring
  have h := count_layers S c (fun j => max (w j) 0) k f hf (le_max_right _ _)
    (fun j => max_le_max (hw j) le_rfl)
    (fun j hj => (cum j).le.trans (size j hj))
    (fun j hj x hx => max_le (bound j hj x hx) (hf x))
  have parts := sum_by_parts c w k
  simp_rw [cum] at parts
  rw [← parts]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hc j)).trans h

#print axioms count_levels

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem word_boundary (X D : Finset G) {d : ℝ}
    (step : ∀ g ∈ D, (boundary X g : ℝ) ≤ d) (j : ℕ) :
    ∀ g ∈ j • D, (boundary X g : ℝ) ≤ j * d := by
  induction j with
  | zero =>
    intro g hg
    have h : g = 0 := by simpa using hg
    subst g
    simp [boundary, shift]
  | succ j ih =>
    intro g hg
    rw [succ_nsmul, mem_add] at hg
    obtain ⟨a,ha,b,hb,rfl⟩ := hg
    have h : (boundary X (a+b) : ℝ) ≤ (boundary X a : ℝ) + boundary X b := by
      exact_mod_cast boundary_add X a b
    refine h.trans ((add_le_add (ih a ha) (step b hb)).trans ?_)
    push_cast
    linarith

#print axioms sum_by_parts
#print axioms point_layers
#print axioms count_layers
#print axioms word_boundary


theorem word_overlap (X : Finset G) (hx : X.Nonempty) {g : G} {r : ℝ}
    (h : (boundary X g : ℝ) ≤ r * X.card) :
    max (1-r) 0 ≤ (overlap X g : ℝ)/X.card := by
  have hb : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have he : (boundary X g : ℝ) + overlap X g = X.card := by
    exact_mod_cast boundary_inter X g
  exact max_le ((le_div_iff₀ hb).mpr (by linarith)) (by positivity)

variable [Fintype G]

/-- Both moment bounds with an arbitrary finite sequence c of nominal
    multiplicities. The cover need not have exact cardinalities. -/
theorem layered_bounds (X : Finset G) (hx : X.Nonempty) (S : ℕ → Finset G)
    (c : ℕ → ℝ) (k : ℕ) {r a y t : ℝ} (hr : 0 ≤ r)
    (size : ∀ j ≤ k, cumulative c j ≤ (S j).card)
    (loss : ∀ j ≤ k, ∀ g ∈ S j, (boundary X g : ℝ) ≤ j*r*X.card)
    (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (cap : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ x ∈ X, ψ x‖^2 ≤ (X.card : ℝ)^2 * a^2) :
    (∑ j ∈ range (k+1), c j * max (1-j*r) 0) ≤ X.card ∧
    (∑ j ∈ range (k+1), c j * (max (1-j*r-y*t) 0)^2) ≤
        (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) := by
  let ρ : G → ℝ := fun g => (overlap X g : ℝ)/X.card
  have lo (j : ℕ) (hj : j ≤ k) (g : G) (hg : g ∈ S j) : max (1-j*r) 0 ≤ ρ g :=
    word_overlap X hx (loss j hj g hg)
  have decreasing (j : ℕ) : 1 - (↑(j+1 : ℕ) : ℝ)*r ≤ 1 - j*r := by push_cast; linarith
  constructor
  · refine le_trans ?_ (discrete_first X ρ hx (fun _ => le_rfl))
    exact count_layers S c (fun j => max (1-j*r) 0) k ρ
      (fun _ => by unfold ρ; positivity) (le_max_right _ _)
      (fun j => max_le_max (decreasing j) le_rfl) size lo
  · refine le_trans ?_ (discrete_second X ρ hx hy ht density (fun _ => le_rfl) cap)
    refine count_layers S c (fun j => (max (1-j*r-y*t) 0)^2) k
      (fun g => (max (ρ g-y*t) 0)^2) (fun _ => sq_nonneg _) (sq_nonneg _) ?_ size ?_
    · exact fun j => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_right (decreasing j) _) le_rfl) 2
    · intro j hj g hg
      have hjg := (le_max_left _ _).trans (lo j hj g hg)
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hjg _) le_rfl) 2

#print axioms word_overlap
#print axioms layered_bounds

end Arxiv.«2612.03591».Moment
