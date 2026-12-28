/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import QuietSide
public import Progressions

/-!
# A short progression reached with the support bounds recorded
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Lift

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G}

theorem fixed_progression (ha : IsZeroSumFree A) (hm : 500 ≤ A.card)
    (inv : (involutions A).card ≤ 8) (march : March A C) (quiet : Quiet C) :
    Progression C := by
  obtain ⟨Z,shape,thick,moves⟩ := quiet_side ha inv march quiet
  have order : 145*C.card ≤ Fintype.card G := by
    have upper := card_le_card march.route.1
    have h := third_at_500 ha hm
    have hn := card_le_univ (sums A id)
    nlinarith [Nat.mul_le_mul_right A.card hm]
  obtain ⟨ε,p|p⟩ := common_parameters shape thick order moves
  · exact low_density shape p
  · exact high_density shape p

theorem short_stop (ha : IsZeroSumFree A) (hm : 500 ≤ A.card) (hi : A.card < 1000)
    (limit : 2*(sums A id).card ≤ A.card*(A.card+1))
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, Route C A ∧ 200 ≤ C.card ∧ Progression C := by
  obtain ⟨B,start⟩ := begin_march hm hi limit ha gen
  obtain ⟨C,endpt,quiet⟩ := march_to_quiet ha start
  exact ⟨C,endpt.route,endpt.large,
    fixed_progression ha hm (eight_at_start hm hi limit ha) endpt quiet⟩

#print axioms fixed_progression
#print axioms short_stop

end Arxiv.«2612.03591».Threshold
