/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Layers

/-!
# Word length and the initial growth calculation

This is the passage from (5) to (6) in effective.md. No global lower
bound for the size of a subset-sum set is assumed in this passage.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Support
open scoped Pointwise

noncomputable def intercept (x v : ℝ) (j : ℕ) : ℝ :=
  1 + j*x + v*j*(j-1 : ℝ)/2

/-- Ball of radius zero has one point. Stop counting at 2b points. -/
noncomputable def estimate (b x v : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => min (2*b) (x+j*v)

theorem estimate_mono {b x v : ℝ} (hb : 1 ≤ b) (hx : 1 ≤ x) (hv : 0 ≤ v) (j : ℕ) :
    estimate b x v j ≤ estimate b x v (j+1) := by
  cases j with
  | zero => simp only [estimate,Nat.cast_zero,zero_mul,add_zero,le_min_iff]; constructor <;> linarith
  | succ j =>
    simp only [estimate]
    apply min_le_min le_rfl
    push_cast
    linarith

theorem estimate_sum {b x v : ℝ} (j : ℕ) (before : ∀ i : ℕ, i < j → x+i*v ≤ 2*b) :
    (∑ i ∈ range (j+1), estimate b x v i) = intercept x v j := by
  induction j with
  | zero => simp [estimate,intercept]
  | succ j ih =>
    have h : ∀ i : ℕ, i < j → x+i*v ≤ 2*b := fun i hi => before i (hi.trans (Nat.lt_succ_self _))
    rw [sum_range_succ, ih h, estimate, min_eq_right (before j (Nat.lt_succ_self _))]
    unfold intercept
    push_cast
    ring

/-- The weighted sum of intersection sizes is bounded by counting ordered
    pairs. This version uses the whole piece ending at j+1. -/
theorem word_piece {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X D : Finset G) {b x v d : ℝ} (j : ℕ) (card : (X.card : ℝ) = b)
    (hb : 1 ≤ b) (hx : 1 ≤ x) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (step : ∀ g ∈ D, (boundary X g : ℝ) ≤ d)
    (growth : ∀ i : ℕ, i ≤ j → min (2*b) (x+i*v) ≤ ((i+1) • D).card)
    (before : ∀ i : ℕ, i < j → x+i*v ≤ 2*b) (stop : 2*b ≤ x+j*v) :
    b^2 ≤ d * (2*(j+1 : ℝ)*b - intercept x v j) := by
  let w : ℕ → ℝ := fun i => b-i*d
  have hw (i : ℕ) : w (i+1) ≤ w i := by unfold w; push_cast; linarith
  have sizes (i : ℕ) (hi : i ≤ j+1) : estimate b x v i ≤ (i • D).card := by
    cases i with
    | zero => simp [estimate]
    | succ i => exact growth i (Nat.le_of_succ_le_succ hi)
  have bound (i : ℕ) (_ : i ≤ j+1) (g : G) (hg : g ∈ i • D) :
      w i ≤ (overlap X g : ℝ) := by
    have he : (boundary X g : ℝ) + overlap X g = X.card := by exact_mod_cast boundary_inter X g
    have ht := word_boundary X D step i g hg
    unfold w
    linarith
  have h := count_levels (fun i => i • D) (estimate b x v) w (j+1)
    (fun g => (overlap X g : ℝ)) (fun _ => by positivity) hw
    (by simp [estimate]) (estimate_mono hb hx hv) sizes bound
  have diff (i : ℕ) : w i - w (i+1) = d := by unfold w; push_cast; ring
  simp_rw [diff] at h
  rw [← sum_mul, estimate_sum j before, estimate, min_eq_left stop,
    total_overlap_eq, card] at h
  unfold w at h
  push_cast at h
  linear_combination h

#print axioms estimate_mono
#print axioms estimate_sum
#print axioms word_piece

end Arxiv.«2612.03591».Moment
