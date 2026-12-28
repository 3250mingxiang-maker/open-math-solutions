/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LayerSums
public import Radius

/-!
# Converting linear expansion into nominal multiplicities
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

noncomputable def masses (u d : ℝ) : ℕ → ℝ
  | 0 => -d*u
  | _+1 => u

theorem masses_sum (u d : ℝ) (k : ℕ) :
    cumulative (masses u d) k = u*(k-d) := by
  unfold cumulative
  rw [sum_range_succ']
  simp only [masses,sum_const,card_range,nsmul_eq_mul]
  ring

theorem mass_weights (u d : ℝ) (k : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ range (k+1), masses u d j * w j) =
      u*((∑ j ∈ range (k+1), w j)-(1+d)*w 0) := by
  rw [sum_range_succ',sum_range_succ' _ k]
  simp only [masses,← mul_sum]
  ring

variable {ε e z t c d α : ℝ} {k : ℕ}

theorem square_test (hp : 0 ≤ α*c) (hd : 0 ≤ d) (he : 0 < ε)
    (small : ε ≤ e) (hz : 0 ≤ z) (cut : t ≤ z) (endpt : t < ((k : ℝ)+1)*ε) :
    α*c*((z^3-(z-t)^3)/3-e*(1+d)*z^2) ≤
      ε*∑ j ∈ range (k+1), masses (α*c) d j * (max (z-j*ε) 0)^2 := by
  rw [mass_weights,mul_left_comm ε]
  simp only [Nat.cast_zero,zero_mul,sub_zero,max_eq_left hz]
  apply mul_le_mul_of_nonneg_left _ hp
  have hs := overlap_squares he cut endpt hz
  have hc := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ (1+d)*z^2)
  linarith

theorem linear_test (hp : 0 ≤ α*c) (hd : 0 ≤ d) (he : 0 < ε)
    (small : ε ≤ e) (le : t ≤ 1) (hk : (k : ℝ)*ε ≤ t) (next : t < ((k : ℝ)+1)*ε) :
    α*c*(2*t-t^2-e*(2+2*d-t)) ≤
      2*ε*∑ j ∈ range (k+1), masses (α*c) d j * max (1-j*ε) 0 := by
  rw [mass_weights,mul_left_comm (2*ε)]
  simp only [Nat.cast_zero,zero_mul,sub_zero,max_eq_left zero_le_one]
  apply mul_le_mul_of_nonneg_left _ hp
  have hs := overlap_linear he le hk next
  have hc := mul_le_mul_of_nonneg_right small (show 0 ≤ 2+2*d-t by linarith)
  linarith

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}

theorem mass_bound (he : 0 < ε) (hk : (k : ℝ)*ε ≤ t) (exp : Expansion D c α d ε t)
    (j : ℕ) (hj : j ≤ k) :
    cumulative (masses (α*c) d) j ≤ (j • D).card := by
  rw [masses_sum]
  exact exp j ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) he.le).trans hk)

#print axioms masses_sum
#print axioms mass_weights
#print axioms square_test
#print axioms linear_test
#print axioms mass_bound

end Arxiv.«2612.03591».Lift
