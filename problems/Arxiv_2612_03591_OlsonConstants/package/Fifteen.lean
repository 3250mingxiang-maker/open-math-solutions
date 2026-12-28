/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FifthSupport

/-!
# A short support computation at size fifteen
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Moment Growth

open Fifth

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem fifteen_budget (i : ℕ) (lim : i ≤ 15) (small : 2^i*(15-i+1) < 52) : i ≤ 3 := by
  interval_cases i <;> norm_num at *

theorem fifteen_support (ha : IsZeroSumFree A) (eq : A.card = 15) :
    52 ≤ (sums A id).card := by
  let L := AddSubgroup.closure (A : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨C,size,hc,num,gen⟩ := restrict_to L AddSubgroup.subset_closure ha
  have h := size.trans eq
  by_contra! small
  have cost := involution_budget hc
  rw [h] at cost
  have hj := fifteen_budget (involutions C).card
    ((card_le_card (filter_subset _ _)).trans h.le) (by omega)
  have bound := fifth_chain (m := 16) (fun D _ hd => support_fifth hd) hc (gen le_rfl)
    (by omega) (by omega) hj (u := 0) (by simpa using card_le_univ (sums C id))
    (by rw [h]; decide +kernel)
  omega

def groundLimit (a : ℕ) : ℕ := if a = 15 then 52 else max (a+1) ((a*a+4)/5)

theorem ground_limit (ha : IsZeroSumFree A) :
    groundLimit A.card ≤ (sums A id).card := by
  unfold groundLimit
  split
  · exact fifteen_support ha (by assumption)
  · have := linear_support ha
    have := support_fifth ha
    omega

#print axioms fifteen_budget
#print axioms fifteen_support
#print axioms ground_limit

end Arxiv.«2612.03591».Threshold
