/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ScaleRates

/-!
# Iterating the moment bound from integer witnesses
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Lift

/-- The parameters are in units of 1/10000. The attempted radius is
    the previous radius capped at the new intercept. -/
structure Mark where
  shift : ℕ
  peak : ℕ
  radius : ℕ

def jump (r y e g d t : ℕ) (w : Mark) : Bool :=
  let z := 10000-y*w.shift/10000
  squareTest r y e g d (min t z) w.shift z w.peak &&
    decide (0 < w.peak ∧ 100*e ≤ 26*w.peak ∧ e ≤ w.radius ∧ 20*w.radius ≤ 31*w.peak)

/-- The initial expansion has slope I and zero cost. Later expansions
    have slope L and cost K. -/
structure Parameters where
  I : ℕ
  L : ℕ
  K : ℕ

def climb (p : Parameters) (r y e : ℕ) : ℕ → ℕ → ℕ → List Mark → Bool
  | g,d,t,[] => massTest r e g d t
  | g,d,t,w :: ws => jump r y e g d t w && climb p r y e p.L p.K w.radius ws

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {Z D : Finset G} {ε : ℝ} {c r y e t g d : ℕ} {p : Parameters} {w : Mark}

/-- The expansion step supplied by the character lift under the assumption
    that the required progression is absent. -/
def Response (p : Parameters) (D Z : Finset G) (c : ℕ) : Prop :=
  ∀ (ε a v : ℝ), 0 < ε → 0 < a → ε ≤ 0.26*a →
    (∀ x ∈ D, (boundary Z x : ℝ) ≤ ε*Z.card) →
    Peak Z a → ε ≤ v → 2*v ≤ 3.1*a →
    Expansion D c (deci p.L) (deci p.K) ε v

set_option maxHeartbeats 1400000

theorem apply_jump (answer : Response p D Z c)
    (facts : RateTest D Z c ε (deci e) (deci y) (deci r))
    (grow : Expansion D c (deci g) (deci d) ε (deci t))
    (test : jump r y e g d t w = true) :
    Expansion D c (deci p.L) (deci p.K) ε (deci w.radius) := by
  simp only [jump,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨step,pos,limit,early,fit⟩ := test
  obtain ⟨lt,eq,pass⟩ := square_test step
  let z := 10000-y*w.shift/10000
  have less : Expansion D c (deci g) (deci d) ε (deci (min t z)) :=
    fun j hj => grow j (hj.trans (monotone (min_le_left _ _)))
  have high := sharpened_peak facts less (nn _) (nn _) (nn _) lt eq (nn _) pass
  have pos' : 0 < deci w.peak := by unfold deci; positivity
  have limit' : deci e ≤ 0.26*deci w.peak := by
    have h : 100*(e : ℝ) ≤ 26*w.peak := by exact_mod_cast limit
    unfold deci
    linarith only [h]
  have fit' : 2*deci w.radius ≤ 3.1*deci w.peak := by
    have h : 20*(w.radius : ℝ) ≤ 31*w.peak := by exact_mod_cast fit
    unfold deci
    linarith only [h]
  exact answer ε _ _ facts.positive pos' (facts.limit.trans limit') facts.moves high
    (facts.limit.trans (monotone early)) fit'

theorem no_climb {ws : List Mark} (answer : Response p D Z c)
    (facts : RateTest D Z c ε (deci e) (deci y) (deci r))
    (grow : Expansion D c (deci g) (deci d) ε (deci t))
    (test : climb p r y e g d t ws = true) : False := by
  induction ws generalizing g d t with
  | nil =>
    obtain ⟨le,pass⟩ := mass_test (show massTest r e g d t = true from test)
    exact sharpened_finish facts grow (nn _) (nn _) (nn _) le pass
  | cons w ws ih =>
    rw [climb,Bool.and_eq_true] at test
    exact ih (apply_jump answer facts grow test.1) test.2

#print axioms apply_jump
#print axioms no_climb

end Arxiv.«2612.03591».Rates
