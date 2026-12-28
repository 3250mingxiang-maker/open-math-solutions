/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Signal
public import Directions

/-!
# Exact finite sums of the two overlap weights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

variable {ε t z : ℝ} {k : ℕ}

theorem rounded_radius (he : 0 < ε) (ht : 0 ≤ t) :
    ∃ k : ℕ, (k : ℝ)*ε ≤ t ∧ t < ((k : ℝ)+1)*ε :=
  ⟨⌊t/ε⌋₊,(le_div_iff₀ he).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)⟩

theorem cube_difference (x : ℝ) (he : 0 ≤ ε) :
    (max x 0)^3-(max (x-ε) 0)^3 ≤ 3*ε*(max x 0)^2 := by
  let a := max x 0
  let b := max (x-ε) 0
  have bl : 0 ≤ b := le_max_right _ _
  have ba : b ≤ a := max_le_max (by linarith) le_rfl
  have ab : a-b ≤ ε := by
    have : a ≤ ε+b := max_le (by have : x-ε ≤ b := le_max_left _ _; linarith)
      (by linarith)
    linarith
  have al := bl.trans ba
  change a^3-b^3 ≤ 3*ε*a^2
  calc
    _ = (a-b)*(a^2+a*b+b^2) := by ring
    _ ≤ ε*(3*a^2) := by
      refine mul_le_mul ab ?_ (by positivity) he
      nlinarith [pow_le_pow_left₀ bl ba 2,mul_le_mul_of_nonneg_left ba al]
    _ = _ := by ring

theorem overlap_squares (he : 0 < ε) (ht : t ≤ z) (hk : t < ((k : ℝ)+1)*ε)
    (hz : 0 ≤ z) :
    (z^3-(z-t)^3)/3 ≤ ε*∑ j ∈ range (k+1), (max (z-j*ε) 0)^2 := by
  let w (j : ℕ) := (max (z-(j : ℝ)*ε) 0)^3
  have low (j : ℕ) (_ : j ∈ range (k+1)) :
      w j-w (j+1) ≤ 3*ε*(max (z-(j : ℝ)*ε) 0)^2 := by
    unfold w
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
    exact cube_difference _ he.le
  have h := sum_le_sum low
  rw [sum_range_sub',← mul_sum] at h
  have first : w 0 = z^3 := by simp [w,max_eq_left hz]
  have last : w (k+1) ≤ (z-t)^3 := by
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (by push_cast; linarith) (by linarith)
  linarith

theorem overlap_linear (he : 0 < ε) (ht : t ≤ 1)
    (hk : (k : ℝ)*ε ≤ t) (next : t < ((k : ℝ)+1)*ε) :
    2*t-t^2+ε*t ≤ 2*ε*∑ j ∈ range (k+1), max (1-j*ε) 0 := by
  have form (r : ℕ) : 2*(∑ i ∈ range (r+1), (1-i*ε)) =
      2*((r : ℝ)+1)-r*(r+1 : ℝ)*ε := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ _ (r+1)]
      push_cast
      linarith
  have bound := sum_le_sum (s := range (k+1)) (fun i _ => le_max_left (1-i*ε) 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*ε))
  have fac := mul_nonneg (show 0 ≤ ε-(t-k*ε) by linarith)
    (show 0 ≤ 2-2*t+(t-k*ε) by linarith)
  linear_combination fac - ε * (form k)

#print axioms rounded_radius
#print axioms cube_difference
#print axioms overlap_squares
#print axioms overlap_linear

end Arxiv.«2612.03591».Lift
