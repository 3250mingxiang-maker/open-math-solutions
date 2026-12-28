/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Hold

/-!
# Six more support checks between sizes 500 and 749
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

theorem anchor500 : check 80000000 500 590 = true := by
  decide +kernel

theorem anchor535 : check 80000000 535 613 = true := by
  decide +kernel

theorem anchor565 : check 80000000 565 635 = true := by
  decide +kernel

theorem anchor605 : check 80000000 605 666 = true := by
  decide +kernel

theorem anchor650 : check 80000000 650 702 = true := by
  decide +kernel

theorem anchor700 : check 80000000 700 743 = true := by
  decide +kernel

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}
  {lo hi p : ℕ}

theorem bracket_support (ha : IsZeroSumFree A) (test : check 80000000 lo p = true)
    (lim : lo ≤ 1000) (size : lo ≤ A.card) :
    requirement 80000000 p ≤ (sums A id).card := by
  have h : Through 80000000 lo :=
    fun E _ _ _ B h => initial_range E B (by omega)
  obtain ⟨C,sub,hc⟩ := exists_subset_card_eq size
  have hf : IsZeroSumFree C := fun _ k => ha _ (k.trans sub)
  refine (at_left h test hf hc).trans (card_le_card ?_)
  intro x hx
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
  exact mem_sums.mpr ⟨S,hs.trans sub,rfl⟩

theorem bracket_third (ha : IsZeroSumFree A) (test : check 80000000 lo p = true)
    (lim : lo ≤ 1000) (size : lo ≤ A.card) (high : A.card ≤ hi)
    (h : hi*hi ≤ 3*requirement 80000000 p) :
    A.card*A.card ≤ 3*(sums A id).card :=
  (Nat.mul_le_mul high high).trans
    (h.trans (Nat.mul_le_mul_left 3 (bracket_support ha test lim size)))

theorem third_at_500 (ha : IsZeroSumFree A) (size : 500 ≤ A.card) :
    A.card*A.card ≤ 3*(sums A id).card := by
  by_cases h500 : A.card ≤ 534
  · exact bracket_third ha anchor500 (by decide) (by omega) h500 (by decide)
  by_cases h535 : A.card ≤ 564
  · exact bracket_third ha anchor535 (by decide) (by omega) h535 (by decide)
  by_cases h565 : A.card ≤ 604
  · exact bracket_third ha anchor565 (by decide) (by omega) h565 (by decide)
  by_cases h605 : A.card ≤ 649
  · exact bracket_third ha anchor605 (by decide) (by omega) h605 (by decide)
  by_cases h650 : A.card ≤ 699
  · exact bracket_third ha anchor650 (by decide) (by omega) h650 (by decide)
  by_cases h700 : A.card ≤ 749
  · exact bracket_third ha anchor700 (by decide) (by omega) h700 (by decide)
  exact third_margin ha (by omega)

theorem at_500 (ha : IsZeroSumFree A) (size : 500 ≤ A.card) :
    95791 ≤ (sums A id).card :=
  bracket_support ha anchor500 (by decide) size

theorem secure (hf : IsZeroSumFree A) (hc : 500 < A.card)
    (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (bound : 800*(sums A id).card ≤ 470*A.card*(A.card+1)) {x : G} (hx : x ∈ A) :
    AddSubgroup.closure (A.erase x : Set G) = ⊤ := by
  have he := card_erase_of_mem hx
  have hf' : IsZeroSumFree (A.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
  have big : 500 ≤ (A.erase x).card := by omega
  by_contra fail
  have h := proper_halving hx gen fail
  rw [show A.card = (A.erase x).card+1 by omega] at bound
  nlinarith [third_at_500 hf' big,Nat.mul_le_mul_right (A.erase x).card big]

#print axioms anchor500
#print axioms anchor535
#print axioms anchor565
#print axioms anchor605
#print axioms anchor650
#print axioms anchor700
#print axioms bracket_support
#print axioms bracket_third
#print axioms third_at_500
#print axioms at_500
#print axioms secure

end Arxiv.«2612.03591».Threshold
