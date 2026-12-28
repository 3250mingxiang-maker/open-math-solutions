/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Descent209
public import NextRates
public import BroadLift

/-!
# Descent to a wider progression for sizes 187 through 208
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {i c l I : ℕ} {lines : List Line}

theorem secondary_response (data : Shape C Z) (bad : ¬ Lift.Broad C) :
    Response secondary (directions C) Z C.card := by
  intro ε a v pos ha limit moves peak start allow
  have A : deci secondary.L = 2.75 := by norm_num [deci,secondary]
  have B : deci secondary.K = 0.505 := by norm_num [deci,secondary]
  rw [A,B]
  exact Lift.broad_expansion data bad pos ha limit moves peak start allow

theorem secondary_stops (low : 1 ≤ l)
    (widths : ∀ c : ℕ, l < c → c ≤ 250 → wideEnough c i = true)
    (checked : lines.all (legal secondary) = true) :
    CanStop (G := G) Lift.Broad l i (lookupRate lines) := by
  intro C b N hc hu hf gen inv left right order active cost
  have he := core_card (show FreeWeights C id from hf) (card_pos.mp (by omega))
  have big := Fifth.pair_linear hf (by omega)
  have top := card_le_univ (sums C id)
  obtain ⟨Z,thick,side,moves⟩ := smaller_side (core C id) (max b 1) (by omega) (by omega)
  have check := widths C.card hc hu
  simp only [wideEnough,Bool.and_eq_true,decide_eq_true_eq] at check
  have balls := initial_balls hf gen inv (by omega) hu check.1
  have wide := width_bound hf inv
  unfold width at wide
  have data : Shape C Z := by
    refine ⟨by omega,card_pos.mp (by omega),side,gen,by omega,?_⟩
    intro j
    have h := balls (j+1)
    rw [mul_assoc] at h
    rw [mul_assoc 7]
    omega
  by_contra bad
  refine rates_force checked active data.positive data.nonempty (by omega) order side ?_
    balls (secondary_response data bad)
  intro x hx
  rw [moves]
  exact cost _ hx

def widerSchedule (m : ℕ) : Bool :=
  let t := m*(m+1)/2
  decide (t+1 ≤ 2^7*(m-6)) && traceTest (lookupRate broad) proposed m 79 t 6

set_option maxHeartbeats 20000000
set_option maxRecDepth 15000

theorem wider_schedule : ∀ i : Fin 22, widerSchedule (i.val+187) = true := by
  decide +kernel

theorem reach_broad {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hm : 187 ≤ A.card) (hu : A.card < 209)
    (ha : IsZeroSumFree A) (crit : Critical A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ C, 79 < C.card ∧ Route C A ∧ Lift.Broad C := by
  have widths (c : ℕ) (lo : 79 < c) (hi : c ≤ 250) : wideEnough c 6 = true := by
    have check := basic_widths ⟨c-80,by omega⟩
    change wideEnough (c-80+80) 6 = true at check
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ c)] at check
  have test := wider_schedule ⟨A.card-187,by omega⟩
  change widerSchedule (A.card-187+187) = true at test
  rw [Nat.sub_add_cancel hm] at test
  simp only [widerSchedule,Bool.and_eq_true,decide_eq_true_eq] at test
  have bound := budget (by omega) crit
  refine trace_sound (t := A.card*(A.card+1)/2) (Y := proposed)
    (secondary_stops (by decide) widths broad_checked) (by decide)
    (by omega) (by omega) ha ?_ (by omega) test.1 gen test.2
  intro C sub
  exact proposed_prior G C ((card_le_card sub).trans_lt (by omega))
    (fun _ h => ha _ (h.trans sub))

#print axioms secondary_response
#print axioms secondary_stops
#print axioms wider_schedule
#print axioms reach_broad

end Arxiv.«2612.03591».Rates
