/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Excursion

/-!
# Reaching a progression with at least eighty terms for sizes 225 through 249
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

open Threshold

def oldRates (m : ℕ) : Bool :=
  let t := m*(m+1)/2
  decide (t+1 ≤ 2^8*(m-7)) && traceTest pace proposed m 79 t 7

set_option maxHeartbeats 22000000
set_option maxRecDepth 18000

theorem oldRatesPass225 : ∀ i : Fin 25, oldRates (i.val+225) = true := by
  decide +kernel

theorem oldRates_ok {m : ℕ} (low : 225 ≤ m) (high : m < 250) : oldRates m = true := by
  have check := oldRatesPass225 ⟨m-225,by omega⟩
  change oldRates (m-225+225) = true at check
  rwa [Nat.sub_add_cancel (by omega : 225 ≤ m)] at check

theorem initial_trace {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hm : 225 ≤ A.card) (hu : A.card < 250)
    (ha : IsZeroSumFree A) (crit : Critical A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, 79 < C.card ∧ Route C A ∧ Lift.Progression C := by
  have test := oldRates_ok hm hu
  simp only [oldRates,Bool.and_eq_true,decide_eq_true_eq] at test
  have bound := budget (by omega) crit
  refine trace_sound (t := A.card*(A.card+1)/2) (Y := proposed) (default_stop (l := 79) (i := 7) (by decide) (by decide)) (by decide)
    (by omega) (by omega) ha ?_ (by omega) test.1 gen test.2
  intro C sub
  exact proposed_prior G C ((card_le_card sub).trans_lt (by omega))
    (fun _ h => ha _ (h.trans sub))

#print axioms oldRatesPass225
#print axioms oldRates_ok
#print axioms initial_trace

end Arxiv.«2612.03591».Tariffs
