/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FourierTests

/-!
# A sharper estimate for the discrete sum of squared overlaps
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

variable {ε e z t c d α : ℝ} {k : ℕ}

theorem adjacent_cubes (x : ℝ) (he : 0 ≤ ε) :
    2*((max x 0)^3-(max (x-ε) 0)^3) ≤
      3*ε*((max x 0)^2+(max (x-ε) 0)^2) := by
  let a := max x 0
  let b := max (x-ε) 0
  have bl : 0 ≤ b := le_max_right _ _
  have al : 0 ≤ a := le_max_right _ _
  have ab : a-b ≤ ε := by
    have h : x-ε ≤ b := le_max_left _ _
    have : a ≤ ε+b := max_le (by linarith) (by linarith)
    linarith
  change 2*(a^3-b^3) ≤ 3*ε*(a^2+b^2)
  calc
    _ = (a-b)*(2*(a^2+a*b+b^2)) := by ring
    _ ≤ ε*(3*(a^2+b^2)) :=
      mul_le_mul ab (by nlinarith [sq_nonneg (a-b)]) (by positivity) he
    _ = _ := by ring

theorem trapezoid (he : 0 < ε) (ht : t ≤ z) (hk : t < ((k : ℝ)+1)*ε)
    (hz : 0 ≤ z) :
    (z^3-(z-t)^3)/3 + ε*(z^2-(z-t)^2)/2 ≤
      ε*∑ j ∈ range (k+1), (max (z-j*ε) 0)^2 := by
  let w (j : ℕ) := max (z-(j : ℝ)*ε) 0
  have low (j : ℕ) (_ : j ∈ range (k+1)) :
      2*(w j^3-w (j+1)^3) ≤ 3*ε*(2*w j^2-(w j^2-w (j+1)^2)) := by
    rw [show 2*w j^2-(w j^2-w (j+1)^2) = w j^2+w (j+1)^2 by ring]
    unfold w
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
    exact adjacent_cubes _ he.le
  have h := sum_le_sum low
  rw [← mul_sum,sum_range_sub' (fun j => w j^3),← mul_sum,sum_sub_distrib,
    ← mul_sum,sum_range_sub' (fun j => w j^2)] at h
  have first : w 0 = z := by simp [w,max_eq_left hz]
  have last : w (k+1) ≤ z-t := by
    exact max_le (by push_cast; linarith) (by linarith)
  rw [first] at h
  have pos : 0 ≤ w (k+1) := le_max_right _ _
  change _ ≤ ε*∑ j ∈ range (k+1), w j^2
  linarith only [h,pow_le_pow_left₀ pos last 3,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos last 2) he.le]

theorem square_saving (hp : 0 ≤ α*c) (hd : 0 ≤ d) (he : 0 < ε)
    (small : ε ≤ e) (hz : 0 ≤ z) (cut : t ≤ z) (endpt : t < ((k : ℝ)+1)*ε) :
    α*c*((z^3-(z-t)^3)/3-e*((1/2+d)*z^2+(z-t)^2/2)) ≤
      ε*∑ j ∈ range (k+1), masses (α*c) d j * (max (z-j*ε) 0)^2 := by
  rw [mass_weights,mul_left_comm ε]
  simp only [Nat.cast_zero,zero_mul,sub_zero,max_eq_left hz]
  apply mul_le_mul_of_nonneg_left _ hp
  have hs := trapezoid he cut endpt hz
  have hc := mul_le_mul_of_nonneg_right small
    (by positivity : 0 ≤ (1/2+d)*z^2+(z-t)^2/2)
  linarith only [hc,hs]

#print axioms adjacent_cubes
#print axioms trapezoid
#print axioms square_saving

end Arxiv.«2612.03591».Lift
