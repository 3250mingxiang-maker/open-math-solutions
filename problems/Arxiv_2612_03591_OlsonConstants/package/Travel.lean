/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Allowances
public import Itinerary

/-!
# Room at every restoration from size 200
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h c a k : ℕ} {B : ℤ}

set_option maxHeartbeats 1000000

theorem medium_trip {h c a : ℤ} (hc : 200 ≤ c) (lo : 48 ≤ h)
    (hi : 30*h ≤ 13*c) (small : a*a ≤ 5*h) (size : B ≤ 42) :
    3*((4*B-2)*h-(h-2*a)*c+a*(h-a)) ≤ c^2 := by
  have hp : 0 ≤ h := by omega
  have cp : 0 ≤ c := by omega
  have hh := high_ratio lo small
  nlinarith [mul_le_mul_of_nonneg_right size hp,mul_le_mul_of_nonneg_right hc hp,
    mul_le_mul_of_nonneg_right hh cp,mul_le_mul_of_nonneg_right hi hp,
    mul_le_mul_of_nonneg_right hi cp,sq_nonneg (h-2*a)]

theorem shallow_trip {h c a : ℤ} (hc : 200 ≤ c) (lo : 82 ≤ h)
    (hi : 10*h ≤ 13*c) (small : a*a ≤ 5*h) (size : B ≤ 32) :
    3*((4*B-2)*h-(h-2*a)*c+a*(h-a)) ≤ c^2 := by
  have hp : 0 ≤ h := by omega
  have cp : 0 ≤ c := by omega
  have hz := mul_le_mul_of_nonneg_right (thin_ratio hc hi small) hp
  have ht := mul_le_mul_of_nonneg_right size hp
  have hc' := mul_le_mul_of_nonneg_right hc hp
  by_cases lim : 128 ≤ h
  · nlinarith [mul_le_mul_of_nonneg_right (fifth_ratio lim small) cp,
      mul_le_mul_of_nonneg_right hi cp]
  · nlinarith [mul_le_mul_of_nonneg_right (quarter_ratio lo small) cp,
      mul_le_mul_of_nonneg_right (show h ≤ 128 by omega) cp]

theorem safe_fee (hc : 200 ≤ c) (cap : KernelBounds h a) (size : Safe h c B) :
    3*Fee h a c B ≤ (c : ℤ)^2 := by
  have cp : (200 : ℤ) ≤ c := by omega
  have ca : 0 ≤ ((h : ℤ)-2*a)*c := mul_nonneg (by have := cap.1; omega) (by omega)
  have hh := sq_nonneg ((h : ℤ)-2*a)
  have hp : (0 : ℤ) ≤ h := by omega
  unfold Fee
  rcases size.2 with ⟨cost,hi⟩|⟨hi,cost⟩|⟨lo,hi,cost⟩|⟨lo,hi,cost⟩
  · have x : 5*(h : ℤ) ≤ c := by omega
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 5*(h : ℤ)) x]
  · have x : (h : ℤ) ≤ 47 := by omega
    nlinarith [mul_le_mul_of_nonneg_right cost hp,mul_self_le_mul_self hp x]
  · exact medium_trip cp (by omega) (by omega) (by exact_mod_cast cap.2.1) cost
  · exact shallow_trip cp (by omega) (by omega) (by exact_mod_cast cap.2.1) cost

theorem safe_room (hc : 200 ≤ c) (cap : KernelBounds h a) (size : Safe h c B)
    (le : c ≤ k) : (ceilingAt k : ℤ) < (k : ℤ)^2-Fee h a c B := by
  have fee := safe_fee hc cap size
  have h : 5*ceilingAt k ≤ 3*(k+1)*(k+2) := Nat.mul_div_le _ _
  have u : 5*(ceilingAt k : ℤ) ≤ 3*(k+1 : ℤ)*(k+2 : ℤ) := by exact_mod_cast h
  have hi : (c : ℤ) ≤ k := by omega
  have hk : (200 : ℤ) ≤ k := by omega
  nlinarith [mul_self_le_mul_self (Int.natCast_nonneg c) hi]

#print axioms medium_trip
#print axioms shallow_trip
#print axioms safe_fee
#print axioms safe_room

end Arxiv.«2612.03591».Threshold
