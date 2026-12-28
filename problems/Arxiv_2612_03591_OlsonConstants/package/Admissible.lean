/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import KernelCost
public import Deficit

/-!
# The two endpoint criteria give a common small-kernel bound
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h a m c : ℕ} {B W : ℤ}

theorem safe_exclusion (hm : 500 ≤ m) (le : c ≤ m) (lo : 27 ≤ h)
    (cap : KernelBounds h a) (size : Safe h c B) :
    Fee h a m B + m + 2 < 0 := by
  have mp : (500 : ℤ) ≤ m := by omega
  have sq : (a : ℤ)*a ≤ 5*h := by exact_mod_cast cap.2.1
  unfold Fee
  rcases size.2 with ⟨cost,hi⟩|⟨hi,cost⟩|⟨lower,hi,cost⟩|⟨lower,hi,cost⟩
  · by_cases hn : h ≤ 47
    · exact early_kernel mp (by omega) (by omega)
        (by exact_mod_cast small_square cap hn) (.inr (by omega))
    exact tall_kernel mp (by omega) (by omega) sq (by omega)
  · exact early_kernel mp (by omega) (by omega)
      (by exact_mod_cast small_square cap hi)
      (.inl (by nlinarith [mul_le_mul_of_nonneg_right cost (Int.natCast_nonneg h)]))
  · exact middle_kernel mp (by omega) (by omega) sq cost
  · exact short_kernel mp (by omega) (by omega) sq cost

theorem safe_criteria (hm : 500 ≤ m) (le : c ≤ m)
    (cap : KernelBounds h a) (size : Safe h c B)
    (upper : Upper m h a W B) (low : Cheap m h a W) :
    h ≤ 26 ∧ EndpointSize h m B := by
  have top : h ≤ 26 := by
    by_contra! lo
    have hu := (subtract_cost (J := 0) upper low (by simp) le_rfl).1
    have hneg := safe_exclusion hm le lo cap size
    simp only [Nat.cast_zero, mul_zero] at hu
    omega
  exact ⟨top,size.1,fun _ => safe_small hm le size top,by omega⟩

theorem long_criteria (hc : 720 ≤ c) (le : c ≤ m) (hi : 10*h < 13*c)
    (cap : KernelBounds h a) (size : EndpointSize h c B)
    (upper : Upper m h a W B) (low : Cheap m h a W) :
    h ≤ 26 ∧ EndpointSize h m B := by
  have top := kernel_bound hc le hi cap size upper low
  have hs := size.2.1 (by omega)
  have ht : h ≤ 26 := by
    by_contra! lo
    have hu := (subtract_cost (J := 0) upper low (by simp) le).1
    have hneg : Fee h a c B + c + 2 < 0 :=
      early_kernel (by omega) (by omega) (by omega)
        (by exact_mod_cast small_square cap (by omega)) (.inr hs)
    simp only [Nat.cast_zero, mul_zero] at hu
    omega
  exact ⟨ht,size.1,by omega,by omega⟩

#print axioms safe_exclusion
#print axioms safe_criteria
#print axioms long_criteria

end Arxiv.«2612.03591».Threshold
