/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rough

/-!
# A simple closed form below the rounded guarantee
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support Moment

theorem minimum_rate {b x v : ℝ} (hb : 0 < b) (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v)
    (j : ℕ) : pieceMin x v j ≤ rate b x v j := by
  unfold rate
  apply le_min _ (minima_mono hx hv (Nat.le_succ j))
  split
  · exact le_rfl
  · next he =>
    have pos : 0 < 2*(j+1 : ℝ)*b-intercept x v j := by
      have hp : 0 < (j+1 : ℝ)*b := by positivity
      linarith
    exact piece_minimum hb (by positivity) (by positivity) (by
      rw [div_mul_cancel₀ _ pos.ne'])

theorem rate_fraction {x v d : ℝ} (h : v+1 ≤ x) {j : ℕ}
    (le : pieceMin x v j ≤ d) : v*j ≤ 2*d*(j+1 : ℝ) := by
  unfold pieceMin intercept at le
  rw [div_le_iff₀ (by positivity)] at le
  apply le_of_mul_le_mul_right _ (show 0 < (j+1 : ℝ) by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

theorem loss_fraction {b x v : ℕ} (hb : 0 < b) (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v)
    (hp : 0 < v) :
    ∃ j : ℕ, 2*b ≤ x+j*v ∧ v*j ≤ 2*required b x v*(j+1) := by
  let j := ⌈(2*(b : ℝ)-x)/v⌉₊
  have h : (2*(b : ℝ)-x)/v ≤ (j : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (by exact_mod_cast hp)] at h
  have hit : 2*(b : ℝ) ≤ x+(j : ℝ)*v := by linarith
  have hx' : (v : ℝ)+1 ≤ x := by exact_mod_cast hx
  have hj : ⌈rate b x v j⌉₊ ≤ required b x v := le_max_left _ _
  have le := (minimum_rate (b := (b:ℝ)) (by exact_mod_cast hb) hx'
    (by exact_mod_cast hv) j).trans ((Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hj))
  exact ⟨j,by exact_mod_cast hit,by exact_mod_cast rate_fraction hx' le⟩

theorem near_rate {b x v s c : ℕ} (hb : 0 < b) (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v)
    (hp : 0 < v) (xu : x ≤ 2*c+1) (vl : 2*c ≤ v+12*s)
    (lo : s*c+3 ≤ 4*b) (hi : c ≤ s*s) (pos : 0 < c) :
    c ≤ required b x v + 10*s := by
  obtain ⟨j,hit,frac⟩ := loss_fraction hb hx hv hp
  have hj : s ≤ 4*(j+1) := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith [Nat.mul_le_mul_left j (show v ≤ 2*c by omega)]
  have hc : c ≤ 4*s*(j+1) := by nlinarith [Nat.mul_le_mul_left s hj]
  apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
  nlinarith [Nat.mul_le_mul_right j vl]

#print axioms minimum_rate
#print axioms rate_fraction
#print axioms loss_fraction
#print axioms near_rate

end Arxiv.«2612.03591».Growth
