/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Allowances

/-!
# Eliminating kernel orders at least 27 in the endpoint comparison
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h a m B : ℤ}

set_option maxHeartbeats 1000000

theorem early_kernel (hm : 500 ≤ m) (lo : 27 ≤ h) (hi : h ≤ 47)
    (sq : a*a ≤ 2*h) (cost : (4*B-2)*h ≤ 186*h ∨ 10*(2*B-1)*h ≤ 52*m) :
    (4*B-2)*h-(h-2*a)*m+a*(h-a)+m+2 < 0 := by
  have hp : 0 ≤ h := by omega
  have mp : 0 ≤ m := by omega
  have r := mul_le_mul_of_nonneg_right (low_ratio lo sq) mp
  have c₁ := mul_le_mul_of_nonneg_right hm hp
  have c₂ := mul_le_mul_of_nonneg_right lo mp
  have c₃ := mul_le_mul_of_nonneg_right hi hp
  rcases cost with hh|hh <;> nlinarith [sq_nonneg (h-2*a)]

theorem tall_kernel (hm : 500 ≤ m) (lo : 48 ≤ h) (hi : 5*h ≤ m)
    (sq : a*a ≤ 5*h) (cost : 10*(2*B-1)*h ≤ 52*m) :
    (4*B-2)*h-(h-2*a)*m+a*(h-a)+m+2 < 0 := by
  have hp : 0 ≤ h := by omega
  have mp : 0 ≤ m := by omega
  nlinarith [mul_le_mul_of_nonneg_right (high_ratio lo sq) mp,
    mul_le_mul_of_nonneg_right lo mp,mul_le_mul_of_nonneg_right hi hp,sq_nonneg (h-2*a)]

theorem short_kernel (hm : 500 ≤ m) (lo : 82 ≤ h) (hi : 10*h ≤ 13*m)
    (sq : a*a ≤ 5*h) (cost : B ≤ 32) :
    (4*B-2)*h-(h-2*a)*m+a*(h-a)+m+2 < 0 := by
  have hp : 0 ≤ h := by omega
  have mp : 0 ≤ m := by omega
  nlinarith [mul_le_mul_of_nonneg_right (quarter_ratio lo sq) mp,
    mul_le_mul_of_nonneg_right (thin_ratio (by omega : 200 ≤ m) hi sq) hp,
    mul_le_mul_of_nonneg_right hm hp,mul_le_mul_of_nonneg_right lo mp,
    mul_le_mul_of_nonneg_right cost hp]

theorem mid_ratio (lo : 49 ≤ h) (hi : h ≤ 55) (sq : a*a ≤ 5*h) :
    100*(2*a+1) ≤ 64*h := by
  have : a ≤ 16 := by
    by_contra! high
    nlinarith
  by_cases ha : a ≤ 15
  · omega
  have : a = 16 := by omega
  rw [this] at sq
  omega

theorem middle_kernel (hm : 500 ≤ m) (lo : 48 ≤ h) (hi : 30*h ≤ 13*m)
    (sq : a*a ≤ 5*h) (cost : B ≤ 42) :
    (4*B-2)*h-(h-2*a)*m+a*(h-a)+m+2 < 0 := by
  have hp : 0 ≤ h := by omega
  have mp : 0 ≤ m := by omega
  have H := mul_le_mul_of_nonneg_right cost hp
  have c₁ := mul_le_mul_of_nonneg_right hm hp
  have c₃ := sq_nonneg (h-2*a)
  by_cases l : h = 48
  · subst h
    have ha : a ≤ 15 := by
      by_contra! high
      nlinarith
    have : a*(48-a) ≤ 495 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ha mp]
  by_cases hi' : h ≤ 55
  · have rate := mid_ratio (by omega) hi' sq
    nlinarith [mul_le_mul_of_nonneg_right rate mp,mul_le_mul_of_nonneg_right hi' hp]
  by_cases mid : h ≤ 87
  · have rate : 10*a ≤ 3*h := by
      by_contra! fail
      nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 3*h) fail.le]
    nlinarith [mul_le_mul_of_nonneg_right rate mp,mul_le_mul_of_nonneg_right mid hp,
      mul_le_mul_of_nonneg_right (show 56 ≤ h by omega) mp]
  have rate : 100*a ≤ 24*h := by
    by_contra! fail
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 24*h) fail.le]
  nlinarith [mul_le_mul_of_nonneg_right rate mp,mul_le_mul_of_nonneg_right hi hp,
    mul_le_mul_of_nonneg_right (show 88 ≤ h by omega) mp]

#print axioms early_kernel
#print axioms tall_kernel
#print axioms short_kernel
#print axioms mid_ratio
#print axioms middle_kernel

end Arxiv.«2612.03591».Threshold
