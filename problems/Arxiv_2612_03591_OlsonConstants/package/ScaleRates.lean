/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import VariableRate

/-!
# Clearing the denominators of the moment inequalities
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

/-- The common denominator for all parameters of a row is ten thousand. -/
noncomputable def deci (n : ℕ) : ℝ := ↑n / 10000

def squareTest (r y e g d t u z a : ℕ) : Bool :=
  decide (y ≤ 10000 ∧ u ≤ 10000 ∧ t ≤ z ∧
    10000*z+y*u = 10000^2 ∧
    60000*r*((10000-y)*a^2+y*(10000-u)^2) +
      g*(20000*(z-t)^3+3*e*((10000+2*d)*z^2+10000*(z-t)^2)) <
      g*(20000*z^3))

def massTest (r e g d t : ℕ) : Bool :=
  decide (t ≤ 10000 ∧
    200000000*r + g*(t^2+e*(20000+2*d-t)) < g*(20000*t))

variable {a b r y e g d u t z : ℕ}

theorem nn (a : ℕ) : 0 ≤ deci a := by unfold deci; positivity

theorem monotone {a b : ℕ} (le : a ≤ b) : deci a ≤ deci b :=
  div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)

theorem unit (le : a ≤ 10000) : deci a ≤ 1 := (monotone le).trans (by norm_num [deci])

set_option maxHeartbeats 1800000

theorem square_test (check : squareTest r y e g d t u z a = true) :
    deci t ≤ deci z ∧ deci z = 1-deci y*deci u ∧
    deci r*((1-deci y)*deci a^2+deci y*(1-deci u)^2) <
      deci g*((deci z^3-(deci z-deci t)^3)/3-
        deci e*((1/2+deci d)*deci z^2+(deci z-deci t)^2/2)) := by
  simp only [squareTest,decide_eq_true_eq] at check
  obtain ⟨hy,hu,ht,eq,lt⟩ := check
  refine ⟨monotone ht,?_,?_⟩
  · have h : 10000*(z : ℝ)+y*u = 10000^2 := by exact_mod_cast eq
    unfold deci
    linarith only [h]
  · have h : 60000*(r : ℝ)*((10000-(y : ℝ))*a^2+y*(10000-(u : ℝ))^2) +
        g*(20000*((z : ℝ)-t)^3+3*e*((10000+2*(d : ℝ))*z^2+10000*((z : ℝ)-t)^2)) <
        g*(20000*(z : ℝ)^3) := by
      have h' := Nat.cast_lt (α := ℝ) |>.mpr lt
      push_cast [Nat.cast_sub hy,Nat.cast_sub hu,Nat.cast_sub ht] at h'
      exact h'
    unfold deci
    linarith only [h]

theorem mass_test (check : massTest r e g d t = true) :
    deci t ≤ 1 ∧
      2*deci r < deci g*(2*deci t-deci t^2-deci e*(2+2*deci d-deci t)) := by
  simp only [massTest,decide_eq_true_eq] at check
  obtain ⟨ht,lt⟩ := check
  have h : 200000000*(r : ℝ) + g*((t : ℝ)^2+e*(20000+2*(d : ℝ)-t)) < g*(20000*(t : ℝ)) := by
    have h' := Nat.cast_lt (α := ℝ) |>.mpr lt
    push_cast [Nat.cast_sub (show t ≤ 20000+2*d by omega)] at h'
    exact h'
  refine ⟨unit ht,?_⟩
  unfold deci
  linarith only [h]

#print axioms nn
#print axioms monotone
#print axioms unit
#print axioms square_test
#print axioms mass_test

end Arxiv.«2612.03591».Rates
