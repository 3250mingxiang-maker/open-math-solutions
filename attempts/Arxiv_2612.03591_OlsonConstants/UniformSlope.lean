/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FourthLift

/-!
# A variable slope and intercept for the switched words
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
  {P T : Finset Q} {b g d c : ℕ}

/-- The three parameters are in units of one ten-thousandth. -/
def goodSlope (b g d : ℕ) : Bool :=
  decide (6*g ≤ 11*b ∧
    10000*g ≤ 10000*b + g*d ∧
    240000*g ≤ 270000*b + 12*g*d ∧
    360000*g ≤ 470000*b + 12*g*d ∧
    480000*g ≤ 690000*b + 12*g*d)

set_option maxHeartbeats 1300000

theorem uniform_lift_slope (data : Projection P T 0) (sign : ∀ x ∈ T, -x ∈ T)
    (size : b*c ≤ 10000*(P.card+T.card)) (extra : g*c ≤ 10000*Fintype.card Q)
    (good : goodSlope b g d = true) (r : ℕ) :
    10000*r*(g*c) ≤ 100000000*mixed P T r + g*(d*c) := by
  simp only [goodSlope,decide_eq_true_eq] at good
  obtain ⟨a,h₁,h₂,h₃,h₄⟩ := good
  have far := Nat.mul_le_mul_right c a
  have one := Nat.mul_le_mul_right c h₁
  have two := Nat.mul_le_mul_right c h₂
  have three := Nat.mul_le_mul_right c h₃
  have four := Nat.mul_le_mul_right c h₄
  simp only [add_mul,mul_assoc] at far one two three four
  have s₂ := first_two data sign
  have s₃ := first_three data sign
  have s₄ := first_four data sign
  by_cases small : r < 4
  · interval_cases r
    · simp
    · have h : mixed P T 1 = P.card + T.card := by norm_num [mixed,sum_range_succ]
      rw [h]
      omega
    · omega
    · omega
  have large : 4 ≤ r := by omega
  clear small
  induction r,large using Nat.le_induction with
  | base => omega
  | succ j h ih =>
    have := after_four data (j+1) (by omega)
    have := mixed_inc data.some P j
    rw [Nat.mul_succ,add_mul]
    omega

#print axioms uniform_lift_slope

end Arxiv.«2612.03591».Lift
