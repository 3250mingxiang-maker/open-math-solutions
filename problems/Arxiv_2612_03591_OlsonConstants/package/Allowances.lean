/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fee

/-!
# Endpoint inequalities for the three possible progression heights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h a c m : ℕ} {B : ℤ}

/-- Bounds from the tall, medium and shallow progression constructions. -/
def Safe (h c : ℕ) (B : ℤ) : Prop :=
  1 ≤ B ∧
  ((10*(2*B-1)*h ≤ 52*(c : ℤ) ∧ 5*h ≤ c) ∨
    (h ≤ 47 ∧ B ≤ 47) ∨
    (48 ≤ h ∧ 30*h ≤ 13*c ∧ B ≤ 42) ∨
    (82 ≤ h ∧ 10*h ≤ 13*c ∧ B ≤ 32))

theorem safe_small (hm : 500 ≤ m) (le : c ≤ m) (size : Safe h c B) (lim : h ≤ 26) :
    10*(2*B-1)*h ≤ 52*(m : ℤ) := by
  rcases size.2 with hh|hh|hh|hh
  · omega
  · nlinarith [mul_le_mul_of_nonneg_right hh.2 (Int.natCast_nonneg h)]
  · omega
  · omega

theorem small_square (cap : KernelBounds h a) (hi : h ≤ 47) : a*a ≤ 2*h := by
  have hx := cap.2.2 hi
  unfold Growth.smallValue at hx
  split_ifs at hx <;> simp_all <;> omega

theorem low_ratio {h a : ℤ} (lo : 27 ≤ h) (small : a*a ≤ 2*h) :
    1000*a ≤ 273*h := by
  by_contra! large
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 273*h) large.le]

theorem high_ratio {h a : ℤ} (lo : 48 ≤ h) (small : a*a ≤ 5*h) :
    1000*a ≤ 323*h := by
  by_contra! large
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 323*h) large.le]

theorem thin_ratio {h c a : ℤ} (hc : 200 ≤ c) (hi : 10*h ≤ 13*c) (small : a*a ≤ 5*h) :
    1000*a ≤ 181*c := by
  by_contra! large
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 181*c) large.le]

theorem quarter_ratio {h a : ℤ} (lo : 82 ≤ h) (small : a*a ≤ 5*h) :
    4*a ≤ h := by
  by_contra! large
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ h) large.le]

theorem fifth_ratio {h a : ℤ} (lo : 128 ≤ h) (small : a*a ≤ 5*h) :
    5*a ≤ h := by
  by_contra! large
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ h) large.le]

#print axioms safe_small
#print axioms small_square
#print axioms low_ratio
#print axioms high_ratio
#print axioms thin_ratio
#print axioms quarter_ratio
#print axioms fifth_ratio

end Arxiv.«2612.03591».Threshold
