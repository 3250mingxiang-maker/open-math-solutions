/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Conclusion
public import Schedule
public import FifthSupport

/-!
# Unconditional size bounds in the kernel of a progression
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Bounds Growth

variable {n k : ℕ}

theorem small_value_of_candidate (pos : 0 < n) (le : k ≤ candidate n) : smallValue k ≤ n := by
  have hs := (Nat.mul_le_mul le le).trans_lt (candidate_square pos)
  by_cases low : n ≤ 6
  · have hk : k ≤ 3 := by nlinarith
    interval_cases n <;> interval_cases k <;> first | decide | contradiction
  unfold smallValue
  split_ifs with zero special
  · omega
  · omega
  rcases (covered_iff_candidate (by omega : 7 ≤ n)).mpr le with ⟨he,_⟩|tri|⟨s,h,rfl,eq⟩
  · obtain ⟨a,ha⟩ := he
    rcases Nat.even_or_odd k with ⟨b,h⟩|⟨b,h⟩
    · have e : k*k = 4*(b*b) := by rw [h]; ring
      omega
    · have e : k*k = 4*(b*(b+1))+1 := by rw [h]; ring
      omega
  · rw [mul_add,mul_one] at tri
    by_cases hk : 7 ≤ k
    · omega
    interval_cases k <;> norm_num at * <;> omega
  · have h2 : 2 ≤ s := by omega
    have : (5*s+2)*(5*s+2)+3 ≤ 2*n := by nlinarith
    omega

theorem size_of_excluded {G : Type} [AddCommGroup G] [Fintype G]
    (ex : TargetExcluded G) {A : Finset G} (ha : IsZeroSumFree A) :
    A.card ≤ candidate (Fintype.card G) := by
  have lt := (lt_olsonConstant_of_isZeroSumFree ha).trans_le
    (show olsonConstant G ≤ target G from Nat.sInf_le ex)
  unfold target at lt
  split at lt <;> omega

theorem kernel_size {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hb : IsZeroSumFree B) :
    2*B.card ≤ Fintype.card G ∧ B.card*B.card ≤ 5*Fintype.card G ∧
    (Fintype.card G ≤ 47 → smallValue B.card ≤ Fintype.card G) := by
  refine ⟨half_order hb,(Fifth.support_fifth hb).trans
    (Nat.mul_le_mul_left 5 (card_le_univ _)),fun lo => ?_⟩
  exact small_value_of_candidate Fintype.card_pos (size_of_excluded (Exhaust.through47 G lo) hb)

#print axioms small_value_of_candidate
#print axioms size_of_excluded
#print axioms kernel_size

end Arxiv.«2612.03591».Threshold
