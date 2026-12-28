/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Deficit
public import Allowances

/-!
# A smaller endpoint either forces saturation or excludes the kernel
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {m a h t J : ℕ} {W P : ℤ}

theorem third_ratio (cap : KernelBounds h a) (lo : 18 ≤ h) : 3*a ≤ h := by
  by_contra! bad
  have hi := Nat.mul_le_mul bad.le bad.le
  by_cases small : h ≤ 47
  · nlinarith [small_square cap small,Nat.mul_le_mul_right h lo]
  nlinarith [cap.2.1,Nat.mul_le_mul_right h (show 48 ≤ h by omega)]

theorem triple_excluded (hm : 250 ≤ m) (cap : KernelBounds h a)
    (slim : 5*h < m) (lo : 18 ≤ h) : Fee h a m 3 + m + 2 < 0 := by
  have bound : 3*(a : ℤ) ≤ h := by exact_mod_cast third_ratio cap lo
  have hp : 0 ≤ (h : ℤ) := by omega
  have mp : 0 ≤ (m : ℤ) := by omega
  have dm := mul_le_mul_of_nonneg_right bound mp
  have hs := mul_le_mul_of_nonneg_right (show 5*(h : ℤ) ≤ m by omega) hp
  have hl := mul_le_mul_of_nonneg_right (show (18 : ℤ) ≤ h by omega) mp
  have ht := mul_le_mul_of_nonneg_right (show (250 : ℤ) ≤ m by omega) hp
  unfold Fee
  nlinarith [sq_nonneg ((h : ℤ)-2*a)]

theorem narrow_again (hm : 250 ≤ m) (cap : KernelBounds h a)
    (slim : 5*h < m) (small : t*h ≤ 11+h) (last : 12 ≤ h → t = 1)
    (upper : Upper m h a W (2*t+1)) (low : Cheap m h a P) (eq : W = P + J) :
    h ≤ 17 ∧ h/2 = a ∧ 2*h*J < m := by
  have hi : h ≤ 17 := by
    by_contra! large
    have fee := (subtract_cost upper low eq le_rfl).1
    rw [last (by omega),show 2*((1 : ℕ) : ℤ)+1 = 3 by norm_num] at fee
    have neg := triple_excluded hm cap slim large
    have zp : 0 ≤ 2*(h : ℤ)*J := by positivity
    omega
  obtain ⟨hu,miss⟩ := subtract_cost upper low eq (Nat.zero_le _)
  have ht : (t : ℤ)*h ≤ 11+h := by exact_mod_cast small
  have hl : (4*(2*(t : ℤ)+1)-2)*h+(a : ℤ)*(h-a)+2 < m := by
    by_cases high : 12 ≤ h
    · rw [last high]
      norm_num
      have hh : (h : ℤ)^2 ≤ 17^2 := pow_le_pow_left₀ (by omega) (by omega) _
      nlinarith [sq_nonneg ((h : ℤ)-2*a)]
    have hh : (h : ℤ)^2 ≤ 11^2 := pow_le_pow_left₀ (by omega) (by omega) _
    nlinarith [sq_nonneg ((h : ℤ)-2*a)]
  have hp : 0 ≤ 2*(h : ℤ)*J := by positivity
  unfold Fee at hu
  simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero] at hu
  refine ⟨hi,?_,?_⟩
  · by_contra h
    linarith [miss h]
  · have hu' : 2*(h : ℤ)*J < m := by linarith
    exact_mod_cast hu'

#print axioms third_ratio
#print axioms triple_excluded
#print axioms narrow_again

end Arxiv.«2612.03591».Threshold
