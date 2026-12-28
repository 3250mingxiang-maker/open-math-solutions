/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRates
public import Descent187

/-!
# Changing rates and the stopping condition at size 80
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def chooseRate (cut : ℕ) (small large : ℕ → ℕ → ℕ → ℕ) (b N c : ℕ) : ℕ :=
  if cut ≤ c then large b N c else small b N c

theorem compound_stops {l cut i : ℕ} {X Z : Finset G → Prop}
    {small large : ℕ → ℕ → ℕ → ℕ} (step : CanStop X l i small)
    (next : CanStop Z (cut-1) i large) :
    CanStop (fun C => X C ∨ cut ≤ C.card ∧ Z C) l i (chooseRate cut small large) := by
  intro C b N hc hu hf gen inv left right order active cost
  by_cases hi : cut ≤ C.card
  · simp only [chooseRate,hi,↓reduceIte] at active cost
    exact Or.inr ⟨hi,next C b N (by omega) hu hf gen inv left right order active cost⟩
  simp only [chooseRate,hi,↓reduceIte] at active cost
  exact Or.inl (step C b N hc hu hf gen inv left right order active cost)

def splitRate := chooseRate 80 (lookupRate lowerRows) (lookupRate upperRows)

def splitSchedule (m : ℕ) : Bool :=
  let t := m*(m+1)/2
  decide (t+1 ≤ 2^7*(m-6)) && traceTest splitRate proposed m 61 t 6

set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

theorem split_widths : ∀ j : Fin 189, wideEnough (j.val+62) 6 = true := by
  decide +kernel

theorem split_schedule : ∀ i : Fin 21, splitSchedule (i.val+166) = true := by
  decide +kernel

theorem split_allowed :
    CanStop (G := G) (fun C => Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Broad C) 61 6 splitRate := by
  have widths (c : ℕ) (lo : 61 < c) (hi : c ≤ 250) : wideEnough c 6 = true := by
    have check := split_widths ⟨c-62,by omega⟩
    change wideEnough (c-62+62) 6 = true at check
    rwa [Nat.sub_add_cancel (by omega : 62 ≤ c)] at check
  exact compound_stops (table_stops (by decide) widths lowerRows_checked)
    (secondary_stops (by decide) (fun c lo => widths c (by omega)) upperRows_checked)

theorem reach_split {A : Finset G} (hm : 166 ≤ A.card) (hu : A.card < 187)
    (ha : IsZeroSumFree A) (crit : Critical A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, 61 < C.card ∧ Route C A ∧ (Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Broad C) := by
  have test := split_schedule ⟨A.card-166,by omega⟩
  change splitSchedule (A.card-166+166) = true at test
  rw [Nat.sub_add_cancel hm] at test
  simp only [splitSchedule,Bool.and_eq_true,decide_eq_true_eq] at test
  have bound := budget (by omega) crit
  refine trace_sound (t := A.card*(A.card+1)/2) (Y := proposed)
    split_allowed (by decide) (by omega) (by omega) ha ?_ (by omega) test.1 gen test.2
  intro C sub
  exact proposed_prior G C ((card_le_card sub).trans_lt (by omega))
    (fun _ h => ha _ (h.trans sub))

#print axioms compound_stops
#print axioms split_widths
#print axioms split_schedule
#print axioms split_allowed
#print axioms reach_split

end Arxiv.«2612.03591».Rates
