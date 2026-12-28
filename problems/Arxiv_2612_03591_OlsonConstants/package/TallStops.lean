/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DoubleRates
public import Descent166
public import LongerLift
public import EarlyGrowth

/-!
# The valid stopping conditions above sizes 51 and 79
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {i c l I : ℕ} {lines : List Line} {param : Parameters} {goal : Finset G → Prop}

def readyAt (c i I : ℕ) : Bool :=
  adequate c i I && decide (19*c ≤ 10*(2*c+1-min c i))

theorem active_stops (low : 1 ≤ l)
    (widths : ∀ c : ℕ, l < c → c ≤ 250 → readyAt c i param.I = true)
    (checked : lines.all (legal param) = true)
    (reply : ∀ (C Z : Finset G), 0 < C.card → Z.Nonempty → 2*Z.card ≤ Fintype.card G →
      AddSubgroup.closure (C : Set G) = ⊤ → 19*C.card ≤ 10*(directions C).card →
      BallEstimate (directions C) C.card param.I → ¬goal C →
      Response param (directions C) Z C.card) :
    CanStop goal l i (lookupRate lines) := by
  intro C b N hc hu hf gen inv left right order active cost
  have he := core_card (show FreeWeights C id from hf) (card_pos.mp (by omega))
  have big := Fifth.pair_linear hf (by omega)
  have top := card_le_univ (sums C id)
  obtain ⟨Z,thick,side,moves⟩ := smaller_side (core C id) (max b 1) (by omega) (by omega)
  have check := widths C.card hc hu
  simp only [readyAt,Bool.and_eq_true,decide_eq_true_eq] at check
  have balls := initial_balls hf gen inv (by omega) hu check.1
  have wide := width_bound hf inv
  unfold width at wide
  have ne : Z.Nonempty := card_pos.mp (by omega)
  by_contra bad
  have answer := reply C Z (by omega) ne side gen (by omega) balls bad
  refine rates_force checked active (by omega) ne (by omega) order side ?_ balls answer
  intro x hx
  rw [moves]
  exact cost _ hx

theorem narrow_widths : ∀ j : Fin 199, readyAt (j.val+52) 6 narrowParameters.I = true := by
  decide +kernel

theorem tall_widths : ∀ j : Fin 171, readyAt (j.val+80) 6 tallParameters.I = true := by
  decide +kernel

theorem narrow_stops :
    CanStop (G := G) Lift.Progression 51 6 (lookupRate narrowRows) := by
  refine active_stops (by decide) ?_ narrowRows_checked ?_
  swap
  · intro C Z hc ne side gen wide balls bad ε a v pos ha limit moves peak start allow
    have A : deci narrowParameters.L = 2.6 := by norm_num [deci,narrowParameters]
    have B : deci narrowParameters.K = 0.425 := by norm_num [deci,narrowParameters]
    rw [A,B]
    exact Lift.early_expansion hc ne gen wide bad pos ha limit moves peak start allow
  · intro c lo hi
    have check := narrow_widths ⟨c-52,by omega⟩
    change readyAt (c-52+52) 6 narrowParameters.I = true at check
    rwa [Nat.sub_add_cancel (by omega : 52 ≤ c)] at check

theorem tall_stops :
    CanStop (G := G) Lift.Longer 79 6 (lookupRate tallRows) := by
  refine active_stops (by decide) ?_ tallRows_checked ?_
  swap
  · intro C Z hc ne side gen wide balls bad ε a v pos ha limit moves peak start allow
    have data : Shape C Z := by
      refine ⟨hc,ne,side,gen,wide,?_⟩
      intro j
      have h := balls (j+1)
      change min (10000*Fintype.card G) (15000*C.card*(j+1)) ≤ _ at h
      have := Nat.zero_le (C.card*(j+1))
      rw [mul_assoc] at h
      rw [mul_assoc 7]
      omega
    have A : deci tallParameters.L = 2.85 := by norm_num [deci,tallParameters]
    have B : deci tallParameters.K = 0.556 := by norm_num [deci,tallParameters]
    rw [A,B]
    exact Lift.longer_expansion data bad pos ha limit moves peak start allow
  · intro c lo hi
    have check := tall_widths ⟨c-80,by omega⟩
    change readyAt (c-80+80) 6 tallParameters.I = true at check
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ c)] at check

#print axioms active_stops
#print axioms narrow_widths
#print axioms tall_widths
#print axioms narrow_stops
#print axioms tall_stops

end Arxiv.«2612.03591».Rates
