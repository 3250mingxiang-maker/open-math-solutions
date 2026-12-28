/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SizeRates

/-!
# Six density ranges suffice to reach size 209
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold

def basicSchedule (m : ℕ) : Bool :=
  let t := m*(m+1)/2
  decide (t+1 ≤ 2^7*(m-6)) && traceTest (lookupRate primary) proposed m 79 t 6

set_option maxHeartbeats 20000000
set_option maxRecDepth 15000

theorem basic_widths : ∀ i : Fin 171, wideEnough (i.val+80) 6 = true := by
  decide +kernel

theorem basic_schedule : ∀ i : Fin 16, basicSchedule (i.val+209) = true := by
  decide +kernel

theorem reach_eighty {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hm : 209 ≤ A.card) (hu : A.card < 225)
    (ha : IsZeroSumFree A) (crit : Critical A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, 79 < C.card ∧ Route C A ∧ Lift.Progression C := by
  have widths (c : ℕ) (lo : 79 < c) (hi : c ≤ 250) : wideEnough c 6 = true := by
    have check := basic_widths ⟨c-80,by omega⟩
    change wideEnough (c-80+80) 6 = true at check
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ c)] at check
  have test := basic_schedule ⟨A.card-209,by omega⟩
  change basicSchedule (A.card-209+209) = true at test
  rw [Nat.sub_add_cancel hm] at test
  simp only [basicSchedule,Bool.and_eq_true,decide_eq_true_eq] at test
  have bound := budget (by omega) crit
  refine trace_sound (t := A.card*(A.card+1)/2) (Y := proposed)
    (table_stops (by decide) widths primary_checked) (by decide)
    (by omega) (by omega) ha ?_ (by omega) test.1 gen test.2
  intro C sub
  exact proposed_prior G C ((card_le_card sub).trans_lt (by omega))
    (fun _ h => ha _ (h.trans sub))

#print axioms basic_widths
#print axioms basic_schedule
#print axioms reach_eighty

end Arxiv.«2612.03591».Rates
