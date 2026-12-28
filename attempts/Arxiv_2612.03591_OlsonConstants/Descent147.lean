/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TrailTest
public import TallStops

/-!
# Variable restoration costs for starting sizes 147 through 165
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold

def jointRate := chooseRate 80 (lookupRate narrowRows) (lookupRate tallRows)

def jointSchedule (m : ℕ) : Bool :=
  let t := m*(m+1)/2
  decide (t+1 ≤ 2^7*(m-6)) && itineraryTest (linearRoom 33) jointRate proposed m 51 t 6

set_option maxHeartbeats 30000000
set_option maxRecDepth 19000

theorem joint_schedule : ∀ i : Fin 19, jointSchedule (i.val+147) = true := by
  decide +kernel

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem joint_allowed :
    CanStop (G := G) (fun C => Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Longer C) 51 6 jointRate :=
  compound_stops narrow_stops tall_stops

theorem reach_joint {A : Finset G} (hm : 147 ≤ A.card) (hu : A.card < 166)
    (ha : IsZeroSumFree A) (crit : Critical A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, 51 < C.card ∧ Trail (linearRoom 33) C A ∧
      (Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Longer C) := by
  have test := joint_schedule ⟨A.card-147,by omega⟩
  change jointSchedule (A.card-147+147) = true at test
  rw [Nat.sub_add_cancel hm] at test
  simp only [jointSchedule,Bool.and_eq_true,decide_eq_true_eq] at test
  have bound := budget (by omega) crit
  refine itinerary_sound (t := A.card*(A.card+1)/2) (Y := proposed)
    joint_allowed (by decide) (by omega) (by omega) ha ?_ (by omega) test.1 gen test.2
  intro C sub
  exact proposed_prior G C ((card_le_card sub).trans_lt (by omega))
    (fun _ h => ha _ (h.trans sub))

#print axioms joint_schedule
#print axioms joint_allowed
#print axioms reach_joint

end Arxiv.«2612.03591».Rates
