/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Border

/-!
# The central interval cost for sets with at least 500 terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h a c L : ℕ} {B : ℤ}

theorem modest_charge {h c a : ℤ} (hc : 500 ≤ c) (lo : 64 ≤ h) (hi : 10*h < 13*c)
    (small : a*a ≤ 5*h) (size : 100*(2*B-1) ≤ 17*c) :
    (4*B-2)*h-(h-2*a)*c+a*(h-a) ≤ 0 := by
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

theorem local_fee (hc : 500 ≤ c) (hi : 10*h < 13*c)
    (cap : KernelBounds h a) (size : EndpointSize h c B) :
    Fee h a c B ≤ 14*c+1024 := by
  by_cases low : h < 64
  · have hh : (h : ℤ)^2 ≤ 64^2 := pow_le_pow_left₀ (by omega) (by omega) _
    have ht : 0 ≤ ((h : ℤ)-2*a)*c := mul_nonneg (by have := cap.1; omega) (by omega)
    unfold Fee
    nlinarith [size.2.1 low,sq_nonneg ((h : ℤ)-2*a)]
  have ht := modest_charge (by exact_mod_cast hc : (500 : ℤ) ≤ c) (h := h)
    (a := a) (by omega) (by exact_mod_cast hi) (by exact_mod_cast cap.2.1) (size.2.2 (by omega))
  unfold Fee
  omega

theorem broad_charge {h a c L : ℤ} (large : 500 ≤ c) (thick : 49 ≤ h)
    (several : 3 ≤ L) (short : 10*L*h < 13*c) (small : a*a ≤ 5*h) :
    (4*(6*L+1)-2)*h-(h-2*a)*c+a*(h-a) ≤ 14*c+1024 := by
  have hq := sq_nonneg (h-2*a)
  by_cases bound : h ≤ 64
  · have hl : 18 ≤ h-2*a := by
      by_contra! bad
      have le : h-17 ≤ 2*a := by omega
      nlinarith [mul_self_le_mul_self (by omega : 0 ≤ h-17) le]
    nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
      mul_self_le_mul_self (by omega : 0 ≤ h) bound]
  · have hl : 100*a ≤ 28*h := by
      by_contra! bad
      nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 28*h) bad.le]
    have hr : 30*h ≤ 13*c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ c),
      mul_le_mul_of_nonneg_right hr (by omega : 0 ≤ h),
      mul_le_mul_of_nonneg_left large (by omega : 0 ≤ h),
      mul_le_mul_of_nonneg_right (show 64 ≤ h by omega) (by omega : 0 ≤ c)]

theorem broad_fee (large : 500 ≤ c) (several : 3 ≤ L) (few : L ≤ 10)
    (fits : c ≤ L*h+a) (short : 10*L*h < 13*c) (small : a*a ≤ 5*h) :
    Fee h a c (6*L+1) ≤ 14*c+1024 := by
  have thick : 49 ≤ h := by
    by_contra! bad
    have le : 20 ≤ a := by nlinarith [Nat.mul_le_mul_right h few]
    nlinarith [Nat.mul_le_mul le le]
  exact broad_charge (by exact_mod_cast large) (by exact_mod_cast thick)
    (by exact_mod_cast several) (by exact_mod_cast short) (by exact_mod_cast small)

#print axioms modest_charge
#print axioms local_fee
#print axioms broad_charge
#print axioms broad_fee

end Arxiv.«2612.03591».Threshold
