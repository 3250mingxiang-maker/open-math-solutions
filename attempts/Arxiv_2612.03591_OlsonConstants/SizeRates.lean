/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RatePremises
public import FirstRates
public import Excursion

/-!
# A certified rate table applied to signed directions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Tariffs Threshold
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {i c l I : ℕ} {lines : List Line}

def adequate (c i I : ℕ) : Bool :=
  let x := 2*c+1-min c i
  decide (I*c ≤ 10000*x ∧ I*c ≤ 10000*Growth.slope x (capacityAt c))

def wideEnough (c i : ℕ) : Bool :=
  adequate c i 14000 && decide (19*c ≤ 10*(2*c+1-min c i))

set_option maxHeartbeats 1100000

theorem initial_balls (hf : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (inv : (involutions C).card ≤ i)
    (low : 2 ≤ C.card) (high : C.card ≤ 250)
    (check : adequate C.card i I = true) :
    BallEstimate (directions C) C.card I := by
  let x := width C i
  let v := Growth.slope x (capacityAt C.card)
  simp only [adequate,decide_eq_true_eq] at check
  change I*C.card ≤ 10000*x ∧ I*C.card ≤ 10000*v at check
  intro j
  cases j with
  | zero => simp
  | succ j =>
    have balls := signed_balls hf gen inv
      (limit_slots proposed_prior hf (by omega) (all_slots low high)) j
    change min (Fintype.card G) (x+j*v) ≤ _ at balls
    have good := Nat.mul_le_mul_left 10000 balls
    have le : I*C.card*(j+1) ≤ 10000*(x+j*v) := by
      nlinarith only [check.1,Nat.mul_le_mul_left j check.2]
    omega

theorem ordinary_response (data : Shape C Z) (bad : ¬ Lift.Progression C) :
    Response phase (directions C) Z C.card := by
  intro ε a v pos ha limit moves peak start allow
  have A : deci phase.L = 2.6 := by norm_num [deci,phase]
  have B : deci phase.K = 0.425 := by norm_num [deci,phase]
  rw [A,B]
  exact Lift.tighter_expansion data bad pos ha limit moves peak start allow

theorem table_stops (low : 1 ≤ l)
    (widths : ∀ c : ℕ, l < c → c ≤ 250 → wideEnough c i = true)
    (checked : lines.all (legal phase) = true) :
    CanStop (G := G) Lift.Progression l i (lookupRate lines) := by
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
    balls (ordinary_response data bad)
  intro x hx
  rw [moves]
  exact cost _ hx

#print axioms initial_balls
#print axioms ordinary_response
#print axioms table_stops

end Arxiv.«2612.03591».Rates
