/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Geometry

/-!
# Bounding the restoration cost and ruling out large kernels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {h a c m U k : ℕ} {B : ℤ}

theorem medium_fee {h c a : ℤ} (hc : 720 ≤ c) (lo : 30 ≤ h) (hi : h < 64)
    (small : a*a ≤ 2*h) (size : 10*(2*B-1)*h ≤ 52*c) :
    (4*B-2)*h-(h-2*a)*c+a*(h-a)+c+2 < 0 := by
  have hl : 100*a ≤ 26*h := by
    by_contra! large
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 26*h) large.le]
  nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
    mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ h),sq_nonneg (h-2*a),
    mul_le_mul_of_nonneg_right hi.le (by omega : 0 ≤ h),
    mul_le_mul_of_nonneg_right lo (by omega : 0 ≤ c)]

theorem intermediate_fee {h c a : ℤ} (hc : 720 ≤ c) (lo : 48 ≤ h) (hi : h < 64)
    (small : a*a ≤ 5*h) (size : 10*(2*B-1)*h ≤ 52*c) :
    (4*B-2)*h-(h-2*a)*c+a*(h-a)+c+2 < 0 := by
  have hl : 100*a ≤ 33*h := by
    by_contra! large
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 33*h) large.le]
  nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
    mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ h),sq_nonneg (h-2*a),
    mul_le_mul_of_nonneg_right hi.le (by omega : 0 ≤ h),
    mul_le_mul_of_nonneg_right lo (by omega : 0 ≤ c)]

theorem large_fee {h c a : ℤ} (hc : 720 ≤ c) (lo : 64 ≤ h) (hi : 10*h < 13*c)
    (small : a*a ≤ 5*h) (size : 100*(2*B-1) ≤ 17*c) :
    (4*B-2)*h-(h-2*a)*c+a*(h-a)+c+2 < 0 := by
  have hs := mul_le_mul_of_nonneg_right size (by omega : 0 ≤ h)
  have ht := mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ h)
  have hq := sq_nonneg (h-2*a)
  by_cases bound : h ≤ 192
  · have hl : 100*a ≤ 28*h := by
      by_contra! large
      nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 28*h) large.le]
    nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
      mul_le_mul_of_nonneg_right bound (by omega : 0 ≤ h),
      mul_le_mul_of_nonneg_right lo (by omega : 0 ≤ c)]
  · have hl : 1000*a ≤ 162*h := by
      by_contra! large
      nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 162*h) large.le]
    nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
      mul_le_mul_of_nonneg_right hi.le (by omega : 0 ≤ h),
      mul_le_mul_of_nonneg_right (show 192 ≤ h by omega) (by omega : 0 ≤ c)]

theorem excluded_fee (hc : 720 ≤ c) (lo : 30 ≤ h) (hi : 10*h < 13*c)
    (cap : KernelBounds h a) (size : EndpointSize h c B) : Fee h a c B + c + 2 < 0 := by
  have h₁ : (720 : ℤ) ≤ c := by exact_mod_cast hc
  unfold Fee
  by_cases s : h < 64
  · by_cases k : 48 ≤ h
    · exact intermediate_fee h₁ (by exact_mod_cast k) (by exact_mod_cast s)
        (by exact_mod_cast cap.2.1) (size.2.1 s)
    have hx := cap.2.2 (by omega)
    have hz : (a : ℤ)*a ≤ 2*h := by
      have : a*a ≤ 2*h := by unfold Growth.smallValue at hx; split_ifs at hx <;> simp_all <;> omega
      exact_mod_cast this
    exact medium_fee h₁ (by exact_mod_cast lo) (by exact_mod_cast s) hz (size.2.1 s)
  exact large_fee h₁ (by omega) (by exact_mod_cast hi)
    (by exact_mod_cast cap.2.1) (size.2.2 (by omega))

theorem fee_bound (hc : 720 ≤ c) (hi : 10*h < 13*c)
    (cap : KernelBounds h a) (size : EndpointSize h c B) :
    Fee h a c B ≤ 14*c+1024 := by
  by_cases lo : 30 ≤ h
  · have := excluded_fee hc lo hi cap size
    omega
  have hh : (h : ℤ)^2 ≤ 30^2 := pow_le_pow_left₀ (by omega) (by omega) _
  have ht : 0 ≤ ((h : ℤ)-2*a)*c := mul_nonneg (by have := cap.1; omega) (by omega)
  unfold Fee
  nlinarith [size.2.1 (by omega),sq_nonneg ((h : ℤ)-2*a)]

theorem room_bound (hm : 1000 ≤ m) (hc : 18*m < 25*c) (hk : c ≤ k) (le : c ≤ m)
    (budget : 2*U ≤ m*(m+1)) : (U : ℤ) < (k : ℤ)^2-(14*c+1024) := by
  have hu : U+(14*c+1024) < k*k := by
    nlinarith [Nat.mul_le_mul hc.le hc.le,Nat.mul_le_mul hk hk,Nat.mul_le_mul_right m hm]
  rw [lt_sub_iff_add_lt,sq]
  exact_mod_cast hu

#print axioms medium_fee
#print axioms intermediate_fee
#print axioms large_fee
#print axioms excluded_fee
#print axioms fee_bound
#print axioms room_bound

end Arxiv.«2612.03591».Threshold
